-- Prove2me | solution 1 for Hlawka310.signed_cases_Box323Off21MaxS2_Box323Off21MaxS3_Box323Off21MaxS10_Box323Off21MaxS11_Box323Off21MaxS12
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:54:49.152578+00:00
-- url     : https://prove2.me/submissions/7f5b2b2a-b0ee-4b15-8dbc-38269cf57f6a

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

private def gridExponents310SharedP499D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230842063201, 10230842063204), (10463366462295, 10463366462298), (10697559688709, 10697559688712),
  (10933408543075, 10933408543078), (11170900123696, 11170900123699), (11410021815598, 11410021815601), (11650761280139, 11650761280142),
  (11893106445138, 11893106445141), (12137045495483, 12137045495486), (12382566864203, 12382566864206), (12629659223958, 12629659223961),
  (12878311478939, 12878311478942), (13128512757140, 13128512757143), (13380252402987, 13380252402990), (13633519970298, 13633519970301),
  (13888305215568, 13888305215571), (14144598091540, 14144598091543), (14402388741060, 14402388741063), (14661667491206, 14661667491209),
  (14922424847650, 14922424847653), (15184651489276, 15184651489279), (15448338263008, 15448338263011), (15713476178862, 15713476178865),
  (15980056405185, 15980056405188), (16248070264103, 16248070264106), (16517509227134, 16517509227137), (16788364910984, 16788364910987),
  (17060629073503, 17060629073506), (17334293609794, 17334293609797), (17609350548473, 17609350548476), (17885792048069, 17885792048072),
  (18163610393560, 18163610393563), (18442797993031, 18442797993034), (18723347374461, 18723347374464), (19005251182620, 19005251182623),
  (19288502176081, 19288502176084), (19573093224334, 19573093224337), (19859017305007, 19859017305010), (20146267501173, 20146267501176),
  (20434836998764, 20434836998767), (20724719084056, 20724719084059), (21015907141256, 21015907141259), (21308394650154, 21308394650157),
  (21602175183864, 21602175183867), (21897242406634, 21897242406637), (22193590071724, 22193590071727), (22491212019361, 22491212019364),
  (22790102174751, 22790102174754), (23090254546158, 23090254546161), (23391663223039, 23391663223042), (23694322374244, 23694322374247),
  (23998226246265, 23998226246268), (24303369161537, 24303369161540), (24609745516801, 24609745516804), (24917349781502, 24917349781505),
  (25226176496246, 25226176496249), (25536220271293, 25536220271296), (25847475785105, 25847475785108), (26159937782924, 26159937782927),
  (26473601075402, 26473601075405), (26788460537259, 26788460537262), (27104511105992, 27104511105995), (27421747780604, 27421747780607),
  (27740165620388, 27740165620391)
]

private def supportGrid310SharedP499D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP499D160N64[i.val]!⟩

private theorem supportGridValid310SharedP499D160N64 : supportGrid310SharedP499D160N64.Valid (499/339:ℚ) (499/339:ℚ) := by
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

private def supportWords_packet3 : Array ℕ := #[886251698877214678909953242998863385373365273342227650480575971906023731491888201496209059881432501087985831812631065633673305860767730487777691288361491383859385160810821479453504443383512386106845407707620448939843762595535801601887796472217415299877169816614727365662743797271805071881132575318344661606993861188010764532479796908803301826856017677765810220662211475145804874856030569674390948631811217019120569,
  940196878706060006257615849950791028315955668447506754534830588471173039289766494351903839440224043333484983584973210999653621545176516447416399549915265386204877824272109631651204654675289308219615228292216131312377252905690635298464153248301396056152532796995055604933441200138762964750958926249293929170486944137646176697427839525636985411269187847684697044330597852322722259475560487093870299132215734824223224,
  408291147735267684856898829605799468721501819941834497477448904164418158930780369237978212646945188466196855288373089246842922119496636869306410673465656611465903840078250578904657584545854481881997516738583429161574455483033470520395260867647261497231131119847060666750528922901266670748355737890996681516923470932568585840804927745886242235248849721497271498612213151077028606371486142781254956509882187001059606,
  957333279935312485990199929776989567896725395514308632310072084913471934854718287045027937014359837684217287990699416383205426045404534329548478056143302204557648216545299766846732106535642471104823247290183330480876856309464479963140409658715895170005235665059175154632962615566460476592248834443508336612418521018498740393874865526584885643109144059916019677368192408201797791059048411309319684104568314319797457,
  419272833980237157990285580524711412160234374638397454370413435866354779514386922251695518562640965909254287814980389556910576729464216810049330629156818826945089468619647932498304675625958406028094330710876733150142659040123969216426150299929914258355041506849535300603242434848376026364965252954181253841560442356032893238671807650188979387786125919821536243074410913931257810386046308250122212772252431017467107,
  949247700203472307980774254521585448997123046070713968776234443094879528669787010398319815978656995481797218855549416795316694620769958348921019877777848821661632442945290210412912721220243722073440599032523734024719396553313390820262608586920916093023084926944173041232382035326447268058885213128838033878630834139534056540586331829346939943204241259517971293711806021407369795170314585677000305408274782007763429,
  125947733940816044079845547842908345223884646941286535916808560471906897345695]

private def model_packet3 : ClippedChartReplay 64 99 6 4 where
  core := ⟨⟨(291254637/257300000:ℚ),(3084356037/1286500000:ℚ),(877/1250:ℚ),(2494430466437/10000000000000:ℚ),(43460567843/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP499D160N64 (by decide) (499/339:ℚ) supportWords_packet3[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1240896017/312500000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983584513339/5000000000000:ℚ),(37794557391/1250000000000:ℚ),(4958387493/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(614885039/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3775525021/125000000000:ℚ),(-27833278649/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9934708814601/10000000000000:ℚ),(3775525021/125000000000:ℚ),(37457906751/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(42758141459/2500000000000:ℚ),(42376987063/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩],![⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(15457256563/10000000000000:ℚ),(15457256563/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩,⟨(133686722763/10000000000000:ℚ),(133686722763/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 99 6 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292050090780042576479469835695920822614955345737784760113840179067788556231362848899102497186690917859135435936382057649171765084405076452851078874444563767659862874573651825037504226868952413105275747236440056222278002998882897176313065212104960 (-2438995170965010268302479/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290973571106172124028840199330990445391525809446979868776284049082438281270867876840095280009327427582178451133828160926010150794375025608067066262336272199886424225606025698644011098993229207228392301964854969035065013088186493563728955128566016 (-2438197639940231624345197/643250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290941220817399896734733104613541896059678733051495483197445689250742331442471084418317017944677353756980132620149248284754221117192059684607970397472261709946276121662677865466793640451978607995471118142630676603555501156774149976459285384237184 (-121908680352598285942683/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289527211053658911279899702986403189514775922431434694565022470880265963426212820028598250055687165723967073282431114430271072071123070197566357719346804122239870348094842747858080492010437640919847534031938466013085823489975439299965688681115776 (-4874252006099507319091143/1286500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291298350293529836697832716735388186240348482216698818508328189158037144667406002982165029570694956205333015880740884086577514625952632501202462206043041045665180898131436247073668004583528601758447506917916878596781716927005711342746329820320000 (-609609552220453297007583/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290147518724436192790083234155692247983356334143351874660490099214389753610546182480404981282180782213479853553169594178482821382406724802261633452552004850398133412695054337656301028703781555105732850178193013502131666690113621420467047796461824 (-4875171161393187009964911/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290579168471239227823666054733060143509621822218889598284657721282903674277742188409639397024277088936551908223229640403407960393387673680416572620051770486706731802929400867222237102805833078912897977206287454345118222485921654244635663921148032 (-4875810676284925926104397/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289689691811597581510078061039075210041040748815540793190796886618742201337010837256161851053415009930793265220766228342862644558749588164594891395627092452988011876884556498608524728420093906123150815275748914972678232114833766594390589199356032 (-2437246435274245141069851/643250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3277560339135806138350677751577688624386132369523915525355763141603769730969234765192677525584577892752024451663782883230519025194236972293493323497672834912793783148383268842580442981947775871777585806022949166071801537511622863584910627155718402 (-2428260079212158538699453/643250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291451193686857857481538605099434850703153997810246806226676147762727049319646951203224723959535056028400955293745713724146900686215038734502564014973794678116131417934156321453597977384500447883891590220672139230749693000333668575076396700541058 (-4877102909695757295566001/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291102425275701132618336661053269871906072554300970284528767077629366071745302813808479044979341054548335020091284365690479936136595382977203311499017731061640301224294761410938158648094138292028128651829174326715886767769712425645521195157528706 (-1219146539980777012794111/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275621952549554862150811187187218919135232214245941510984164735605484436372097035018981184164693242232441653970726192525741158125803396103069416620621962170261744506654872394063760253606238303415148874535552051926690375708502722046687006164930820 (-2426823995832160156739781/643250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3290577527514562833242714693530683460389262484652726404673045432227412009616623910711277697844576411115263672609685058584618880423482454394865838387654670880992954753435007499514163145659465360517141406111888952800741123846846218417707976077758725 (-487580836967939202921353/128650000000000000000000:ℚ) true))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (249/80:ℚ) := by
  decide +kernel

private def supportIndex_packet3 {n : ℕ} (start : ℕ) (bound : start+n≤99) (j : Fin n) :
    Fin 99 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet3 : ∀ j : Fin 64,((model_packet3.core.support (supportIndex_packet3 0 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem supportThrough99 : ∀ j : Fin 35,((model_packet3.core.support (supportIndex_packet3 64 (by decide) j)).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP499D160N64 (499/339:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet3 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet3 offset
    rwa [atIndex] at valid
  by_cases h99 : j.val<99
  · let offset : Fin 35 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet3 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough99 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet3 : ClippedChartTree 99 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3292050090780042576479469835695920822614955345737784760113840179067788556231362848899102497186690917859135435936382057649171765084405076452851078874444563767659862874573651825037504226868952413105275747236440056222278002998882897176313065212104960 (-2438995170965010268302479/643250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290973571106172124028840199330990445391525809446979868776284049082438281270867876840095280009327427582178451133828160926010150794375025608067066262336272199886424225606025698644011098993229207228392301964854969035065013088186493563728955128566016 (-2438197639940231624345197/643250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290941220817399896734733104613541896059678733051495483197445689250742331442471084418317017944677353756980132620149248284754221117192059684607970397472261709946276121662677865466793640451978607995471118142630676603555501156774149976459285384237184 (-121908680352598285942683/32162500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289527211053658911279899702986403189514775922431434694565022470880265963426212820028598250055687165723967073282431114430271072071123070197566357719346804122239870348094842747858080492010437640919847534031938466013085823489975439299965688681115776 (-4874252006099507319091143/1286500000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet3 : packedTree0_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet3 : ClippedChartTree 99 6 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3291298350293529836697832716735388186240348482216698818508328189158037144667406002982165029570694956205333015880740884086577514625952632501202462206043041045665180898131436247073668004583528601758447506917916878596781716927005711342746329820320000 (-609609552220453297007583/160812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3290147518724436192790083234155692247983356334143351874660490099214389753610546182480404981282180782213479853553169594178482821382406724802261633452552004850398133412695054337656301028703781555105732850178193013502131666690113621420467047796461824 (-4875171161393187009964911/1286500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290579168471239227823666054733060143509621822218889598284657721282903674277742188409639397024277088936551908223229640403407960393387673680416572620051770486706731802929400867222237102805833078912897977206287454345118222485921654244635663921148032 (-4875810676284925926104397/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289689691811597581510078061039075210041040748815540793190796886618742201337010837256161851053415009930793265220766228342862644558749588164594891395627092452988011876884556498608524728420093906123150815275748914972678232114833766594390589199356032 (-2437246435274245141069851/643250000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet3 : packedTree1_packet3.check model_packet3 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet3 : ClippedChartTree 99 6 4 :=
  .split 1 false packedTree0_packet3 packedTree1_packet3

private theorem packedTree2OK_packet3 : packedTree2_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet3,packedTree1OK_packet3⟩

private def packedTree3_packet3 : ClippedChartTree 99 6 4 :=
  .leaf (decodeClippedLeaf 16 3277560339135806138350677751577688624386132369523915525355763141603769730969234765192677525584577892752024451663782883230519025194236972293493323497672834912793783148383268842580442981947775871777585806022949166071801537511622863584910627155718402 (-2428260079212158538699453/643250000000000000000000:ℚ) true)

private theorem packedTree3OK_packet3 : packedTree3_packet3.check model_packet3 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet3 : ClippedChartTree 99 6 4 :=
  .split 2 true packedTree2_packet3 packedTree3_packet3

private theorem packedTree4OK_packet3 : packedTree4_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet3,packedTree3OK_packet3⟩

private def packedTree5_packet3 : ClippedChartTree 99 6 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291451193686857857481538605099434850703153997810246806226676147762727049319646951203224723959535056028400955293745713724146900686215038734502564014973794678116131417934156321453597977384500447883891590220672139230749693000333668575076396700541058 (-4877102909695757295566001/1286500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3291102425275701132618336661053269871906072554300970284528767077629366071745302813808479044979341054548335020091284365690479936136595382977203311499017731061640301224294761410938158648094138292028128651829174326715886767769712425645521195157528706 (-1219146539980777012794111/321625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275621952549554862150811187187218919135232214245941510984164735605484436372097035018981184164693242232441653970726192525741158125803396103069416620621962170261744506654872394063760253606238303415148874535552051926690375708502722046687006164930820 (-2426823995832160156739781/643250000000000000000000:ℚ) true))

private theorem packedTree5OK_packet3 : packedTree5_packet3.check model_packet3 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet3 : ClippedChartTree 99 6 4 :=
  .split 0 true packedTree4_packet3 packedTree5_packet3

private theorem packedTree6OK_packet3 : packedTree6_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet3,packedTree5OK_packet3⟩

private def packedTree7_packet3 : ClippedChartTree 99 6 4 :=
  .leaf (decodeClippedLeaf 16 3290577527514562833242714693530683460389262484652726404673045432227412009616623910711277697844576411115263672609685058584618880423482454394865838387654670880992954753435007499514163145659465360517141406111888952800741123846846218417707976077758725 (-487580836967939202921353/128650000000000000000000:ℚ) true)

private theorem packedTree7OK_packet3 : packedTree7_packet3.check model_packet3 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet3 : ClippedChartTree 99 6 4 :=
  .split 1 true packedTree6_packet3 packedTree7_packet3

private theorem packedTree8OK_packet3 : packedTree8_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet3,packedTree7OK_packet3⟩

private theorem tree_checked_packet3 : tree_packet3.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet3=packedTree8_packet3 from rfl]
  exact packedTree8OK_packet3

private theorem numeric310Signed323BoxG15S2Grouped4Support16 (p : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(249/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (249/80:ℚ) (499/160:ℚ) (499/339:ℚ) supportGrid310SharedP499D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP499D160N64,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Signed323BoxG15S2Grouped4Support16 (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet3.core.signs i (model_packet3.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((3084356037/1286500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((291254637/257300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(12494430466437/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)=(12494430466437/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14232853180157/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2494430466437/10000000000000:ℚ):ℚ):ℝ)+(((43460567843/250000000000:ℚ):ℚ):ℝ)=(14232853180157/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (249/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12494430466437/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(249/80:ℚ)) ⟨12494430466437, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232853180157/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(249/80:ℚ)) ⟨14232853180157, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S2Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def supportWords_packet4 : Array ℕ := #[952013864194645046965790749771584549895507137023255178268896985489823846028274006156775357795272271522933021093543882031050540479760298519240016901632830706367788634264288728278734114828248913220239181930771322485893502176643396102052694535752513133615151110127477989488754225446225346901545556887933508135432275451497374362029776025759598706691881155125655184293423554993808363551750468898759494446806894620821768,
  404489721522298001400965288537393918348368868556099598368605480451759161499859295452830051301691257919547566037535390488276734617147981252290947977394517070055848693231455396541817454379238226917056846543916540892339878591619557718554797477697714040454646554212142043470924062189961875776459122430187032222829410791291466417990935416996095740762349782802567907120295722590840622336285902092745775632328637706471286,
  956749671972708041613867919106957534398226211636032375069631509073024462191782590247762555482411145639801068382398083682168643043291540453399820293427874159019142201864393761823891500858856217128756107026147584642342348529441857619335198674846075535926038923539915765886864737274919918385206469223816998989075064068628681507620055369685441692105372459385741255171853426011151146500690591684954783586256110332393509,
  959478821767651859854461102908570218357116155781835248909305467834589150662342002222518605828184787452622689467285240974351483511287405529361792568788581346885377150297494892101055990140799043931484028103141881255658066571533952633256191933504647240036453768447194652313196084939923722616469006998128402386520637054938453119071323410558055779662790091814801574878201582288070777938471804998174778884232979502102732,
  888537060270895237693691008604337225529958775196970235448568291175754797581195357557399357089997417731627447955876847333095421341123486324705567985812361047343248735352987978770801470427330239748029430871039206529400120337200807818041100411932293443473667642071310545002782274507658180834175363131600397424543469487099168951108348845898855624990373383662730242616563773707074567369806658241006189866545843344372233,
  2216939695051367362590906687761826438383616501394855476145632219667812352602300006644215884414411851574907204866938863408562695831788702521403909684185150713356349568642790826187384397105935529511808299142239650867452463636504510462173671616083834935564924769184559266913480060082859871125030004564739066504284875238655259889019632178411]

private def model_packet4 : ClippedChartReplay 128 93 7 4 where
  core := ⟨⟨(1754323661/1546900000:ℚ),(18498477861/7734500000:ℚ),(877/1250:ℚ),(1244427795853/5000000000000:ℚ),(1733933535199/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N128 (by decide) (25/17:ℚ) supportWords_packet4[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(977940849/250000000000:ℚ),(4884646193/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491887632081/2500000000000:ℚ),(37377626631/1250000000000:ℚ),(1211548871/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4983736813453/5000000000000:ℚ),(1870803867/62500000000:ℚ),(4884646193/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37377626631/1250000000000:ℚ),(-27603276193/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1211548871/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2483827853993/2500000000000:ℚ),(37377626631/1250000000000:ℚ),(9271326959/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8461156317/500000000000:ℚ),(1048287583/62500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩],![⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(15257665979/10000000000000:ℚ),(15257665979/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩,⟨(132533419099/10000000000000:ℚ),(132533419099/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet4 : ClippedChartTree 93 7 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3303111336940797578705383688347928243044389709574940271532306300591748099259051223077801266005415374378641868106096762770583874488113037027786932354811462818788775314922092329962529576876498102743368751750490528345368285453693093255624369639383296 (-58850500284013558406673/15469000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302759494991738136135418052462394857450725181939673713963609281601609840054314758064960986049368015911581487675382373125234853996776530568598959008698252698183344968246644647692696074134456343888491541500183161047167842826481915228913112327250176 (-2942211585142233049341941/773450000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3302025831075601755461911645521034719175100774000125466834246610014636075576902462606799008905895398650985558874952003749405714102789131632946499910345460916527743044570093038677903369434280727634396709640619829576987161995261047294327646566908032 (-2941557967048412956504743/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300989840426955784805664873045559554575109791095157553628279551055388111539322678270402433217870014947226014087407920113232486027299521318586748168861610894721067687475449327028419395106595637876833995768211834644264977335223882442155325512876160 (-2940635098177638739083567/773450000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3302316280407402118933504988451038505509729515028240035088460503725548839468165256454392859369534527196702839760029639978832977824905068028587370058247355044842102964438870536768273221914617417950738097871109436520939279897426630445216168310333696 (-2941816709749842088074063/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301222752087341930843429824285425260706851653473638353367108775654442575457316055001094173216425181186975682496806302061478972139351467461603637741727311488632245001368232348778288001868461144943550756790099206769555435548737531454406940444975360 (-147042131122576656684333/38672500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3301724650408072522814837412254500002749356008580593437177350000527383492064438583049623485943912455568492184028746947854118904439984320237104341642673955437711645244870343328574994910452660380602915730293787835285122003572263151338233567012044928 (-2941289688469716799575177/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300690535138486123267387976878216043129162764826531648487383018015676031122108337593392409263748472215987038139287696856122950730755980578430106031426974895121284375440865707802017244450275593418609596409313661370799581444086957903761380763668608 (-1470184238139445802965131/386725000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3290242433742379434311845229438757278964436167934250992819966106565060248055051888891830090170279405623603625480095042742069657067014485653628641825682711536296511336601013801574481842877287313892132609573992220085605912853230827358786970101604611 (-1465530468137151238473843/386725000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302456412898218305604534895611407816544307479818289560671584841332244392883642416173225408116429230794693329227981046489173479673287983772243316282445499107123847026496962479522962707081736126977055260066386490173475908800681799526395912235663490 (-1470970786416061756489929/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302195266364218169970895802439094364453987492116485484585999238773656115005167348927139514290845052683845025839188851225071523585004623370440621275358206227777419202385780124879320445051750213833346436288978609007575175554945766888052093879873666 (-588341789307480566378739/154690000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286123215732605022971860686731360570632996351734609292748333188417080159429409769277117669692550354624116505218153060667218645884096329148304562753712778531262340288053593229363766570385221098641124698976816305589068358503639759920478705185317125 (-585478278956693300717997/154690000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3303176975207871246921094474266644807203832632112062622806911824325451996134410764498003009011871641397052151016494764239399519937814204107501902910496301391771810330162335678693511142860775009816822299110069158804934034306605258649910532389069062 (-1471291732917729232921923/386725000000000000000000:ℚ) true))

private theorem cap_checked_packet4 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (499/160:ℚ) := by
  decide +kernel

private def supportIndex_packet4 {n : ℕ} (start : ℕ) (bound : start+n≤93) (j : Fin n) :
    Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet4 : ∀ j : Fin 64,((model_packet4.core.support (supportIndex_packet4 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough93 : ∀ j : Fin 29,((model_packet4.core.support (supportIndex_packet4 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet4 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP25D8N128 (25/17:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet4 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet4 offset
    rwa [atIndex] at valid
  by_cases h93 : j.val<93
  · let offset : Fin 29 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet4 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough93 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet4 : ClippedChartTree 93 7 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3303111336940797578705383688347928243044389709574940271532306300591748099259051223077801266005415374378641868106096762770583874488113037027786932354811462818788775314922092329962529576876498102743368751750490528345368285453693093255624369639383296 (-58850500284013558406673/15469000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302759494991738136135418052462394857450725181939673713963609281601609840054314758064960986049368015911581487675382373125234853996776530568598959008698252698183344968246644647692696074134456343888491541500183161047167842826481915228913112327250176 (-2942211585142233049341941/773450000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3302025831075601755461911645521034719175100774000125466834246610014636075576902462606799008905895398650985558874952003749405714102789131632946499910345460916527743044570093038677903369434280727634396709640619829576987161995261047294327646566908032 (-2941557967048412956504743/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300989840426955784805664873045559554575109791095157553628279551055388111539322678270402433217870014947226014087407920113232486027299521318586748168861610894721067687475449327028419395106595637876833995768211834644264977335223882442155325512876160 (-2940635098177638739083567/773450000000000000000000:ℚ) true)))

private theorem packedTree0OK_packet4 : packedTree0_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet4 : ClippedChartTree 93 7 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3302316280407402118933504988451038505509729515028240035088460503725548839468165256454392859369534527196702839760029639978832977824905068028587370058247355044842102964438870536768273221914617417950738097871109436520939279897426630445216168310333696 (-2941816709749842088074063/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301222752087341930843429824285425260706851653473638353367108775654442575457316055001094173216425181186975682496806302061478972139351467461603637741727311488632245001368232348778288001868461144943550756790099206769555435548737531454406940444975360 (-147042131122576656684333/38672500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3301724650408072522814837412254500002749356008580593437177350000527383492064438583049623485943912455568492184028746947854118904439984320237104341642673955437711645244870343328574994910452660380602915730293787835285122003572263151338233567012044928 (-2941289688469716799575177/773450000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3300690535138486123267387976878216043129162764826531648487383018015676031122108337593392409263748472215987038139287696856122950730755980578430106031426974895121284375440865707802017244450275593418609596409313661370799581444086957903761380763668608 (-1470184238139445802965131/386725000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet4 : packedTree1_packet4.check model_packet4 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet4 : ClippedChartTree 93 7 4 :=
  .split 1 false packedTree0_packet4 packedTree1_packet4

private theorem packedTree2OK_packet4 : packedTree2_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet4,packedTree1OK_packet4⟩

private def packedTree3_packet4 : ClippedChartTree 93 7 4 :=
  .leaf (decodeClippedLeaf 16 3290242433742379434311845229438757278964436167934250992819966106565060248055051888891830090170279405623603625480095042742069657067014485653628641825682711536296511336601013801574481842877287313892132609573992220085605912853230827358786970101604611 (-1465530468137151238473843/386725000000000000000000:ℚ) true)

private theorem packedTree3OK_packet4 : packedTree3_packet4.check model_packet4 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4_packet4 : ClippedChartTree 93 7 4 :=
  .split 2 true packedTree2_packet4 packedTree3_packet4

private theorem packedTree4OK_packet4 : packedTree4_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet4,packedTree3OK_packet4⟩

private def packedTree5_packet4 : ClippedChartTree 93 7 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302456412898218305604534895611407816544307479818289560671584841332244392883642416173225408116429230794693329227981046489173479673287983772243316282445499107123847026496962479522962707081736126977055260066386490173475908800681799526395912235663490 (-1470970786416061756489929/386725000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3302195266364218169970895802439094364453987492116485484585999238773656115005167348927139514290845052683845025839188851225071523585004623370440621275358206227777419202385780124879320445051750213833346436288978609007575175554945766888052093879873666 (-588341789307480566378739/154690000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3286123215732605022971860686731360570632996351734609292748333188417080159429409769277117669692550354624116505218153060667218645884096329148304562753712778531262340288053593229363766570385221098641124698976816305589068358503639759920478705185317125 (-585478278956693300717997/154690000000000000000000:ℚ) true))

private theorem packedTree5OK_packet4 : packedTree5_packet4.check model_packet4 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6_packet4 : ClippedChartTree 93 7 4 :=
  .split 0 true packedTree4_packet4 packedTree5_packet4

private theorem packedTree6OK_packet4 : packedTree6_packet4.check model_packet4 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet4,packedTree5OK_packet4⟩

private def packedTree7_packet4 : ClippedChartTree 93 7 4 :=
  .leaf (decodeClippedLeaf 16 3303176975207871246921094474266644807203832632112062622806911824325451996134410764498003009011871641397052151016494764239399519937814204107501902910496301391771810330162335678693511142860775009816822299110069158804934034306605258649910532389069062 (-1471291732917729232921923/386725000000000000000000:ℚ) true)

private theorem packedTree7OK_packet4 : packedTree7_packet4.check model_packet4 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree8_packet4 : ClippedChartTree 93 7 4 :=
  .split 1 true packedTree6_packet4 packedTree7_packet4

private theorem packedTree8OK_packet4 : packedTree8_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet4,packedTree7OK_packet4⟩

private theorem tree_checked_packet4 : tree_packet4.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet4=packedTree8_packet4 from rfl]
  exact packedTree8OK_packet4

private theorem numeric310Signed323BoxG15S3Grouped4Support16 (p : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(499/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (499/160:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N128,support_checked_packet4,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet4.sound ⟨hCore,cap_checked_packet4,bank⟩ ranges tree_checked_packet4




private theorem physical310Signed323BoxG15S3Grouped4Support16 (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet4.core.signs i (model_packet4.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18498477861/7734500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((1754323661/1546900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(6244427795853/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)=(6244427795853/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(2844557825381/2000000000000 : ℝ) := by
    change (1:ℝ)+(((1244427795853/5000000000000:ℚ):ℚ):ℝ)+(((1733933535199/10000000000000:ℚ):ℚ):ℝ)=(2844557825381/2000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (499/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6244427795853/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(499/160:ℚ)) ⟨6244427795853, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2844557825381/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(499/160:ℚ)) ⟨2844557825381, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S3Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def supportWords_packet0 : Array ℕ := #[406071352383828333337887530658956150027936554110808404655714884864170566126522305287219677767900739668997333648650349235586542818905520349281236440194081595347449598113742358452288023675409613112745246365131707593655122752099152328406512307353022116154430761778529816498585995676806672865463417615061857295531120854997472987597547648763386115348558984221887630232717132656123181142002547368955731945531485779954388,
  951990790149056265220260032591908454908963835311319074257069918678112159138242162587942420348193293585278913640743372436939213402123161623632436539817064950100526017794106706905829930685201846969722136203163011769665203667738172987726056132445259314997362576246353382158942708240122142284252991736514775131635721674665385504831553293748509372713997493356356316655450774007094639943445887600126927872194404081002543,
  404890442062258645690696308556902253664172959422530400477073010287963073730933868956474665320380742609000402576467215037213336770319790003421659634483669897215627210827611793481884748912048420720940735833548570726107386563956419743187752737098826928713161464560476025387041187110607397642569550578401942926464281024106734108278131982258383329783735714879737989222165712370031839590287055206788737623522466976938369,
  400973888072342579672359903568070379635319485841944327255224655778093286157592796301475011671201140059560854614666641998651276651366381875785828110390655573324295575048864241684864419002904061947463294990948763140852159607929612870478899963744323953432286382050287573084982800486835774169483004977632754471307343694214873792150259188214357124856413906889426749405662239182838120791515555550520880723087876304229101,
  952059434445132218429386941930838508325558908415959897878637628076391607717725550973374519937286457549711323967268675817795041619672115449508566972509855574174748472890423365428208067853317846296172492853483283418466310238756844972590103070342955959779415629706104926450272656735450043310190086685112989260717465785765026755159455497444380407284151187255745427689302273412760639342258041265941442894049762835936330,
  941354442627727987969867294126300017796993595841192454152942134486159643881325451855048541026593723502121880816016741888524607316049089219901624037501175165926889108597561661357555508127560497134033175683814769108208721650829911782820178012063144951298095283012980756590375415084370570533708749468893314179977183772697968372701657047469921859715241984248748138389152010483814138392592080787694090500218158552742403,
  20211717762202493893717146]

private def model_packet0 : ClippedChartReplay 64 97 9 4 where
  core := ⟨⟨(81904297/71300000:ℚ),(9222434667/3921500000:ℚ),(877/1250:ℚ),(2450515990653/10000000000000:ℚ),(1703131696537/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP507D160N64 (by decide) (507/347:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(245972709/312500000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4402918467/1250000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1998633205283/2000000000000:ℚ),(1831479751/156250000000:ℚ),(122973273/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999658097237/1000000000000:ℚ),(3910973049/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(996953125297/1000000000000:ℚ),(17435832749/625000000000:ℚ),(4398732139/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(17419356917/625000000000:ℚ),(-6509265807/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(174631219/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9939383610587/10000000000000:ℚ),(17419356917/625000000000:ℚ),(17289663093/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7854916793/500000000000:ℚ),(38945106661/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1555860141/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1555860141/10000000000000:ℚ),(1555860141/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩],![⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(3482714907/2500000000000:ℚ),(3482714907/2500000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩,⟨(124734122869/10000000000000:ℚ),(124734122869/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 97 9 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3377101786983337103788726921038088558967749623137018694232623038885024048994640224855445933309029806457765563266008351160922061844605317230650172614043826186773846498304940779508577303574245758013932276491608653741737714814396051370732840068468865 (-693327450340467532293957/178250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378567734328246963313284916114376517578603924855649902135141704556116145300822338499385496535136975210110441105398815986320624609980563739770572527669469422044443360933522453077464519148064714386569805113926600630615970112006193804900401464824066 (-1387256832822168106660379/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379422386240635964360653529418627334768081596490632577065093086318908734617178010201005622526772898230917727095251305469690842091187625951734693488998267155954160044921754005812194575279572784872669186942207805415106425349176155919919082131763459 (-69380386887562972961863/17825000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378994200735706082161240774824770309448106548502367957715827156856322083912933344759474155616189305482665232675416623247228650019640694452077653605267299304231005065340745785358769921827491767077206793054778786935478837922985273820077437144608896 (-1387431899739431885591109/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379370370518673165640240673610386863572589194935365283986551464506298839114132022506255902410740307905625700537868628004042942519141061696783841622476320603027200560822690161635748998881971500001611196357352844702894749357992796129838332806770949 (-346896596266615567646259/89125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379194788154251395167579725738383743271052997338479966065603263487583952879354636966004899494172318378933860712129371160682606791807338255403393569181626930599171243350181240542058750833171771766232754666545872055157940565317057664324380691083521 (-10839955204202982688487/2785156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378805777234114667995637181525393439461157560665356572364663728974026375128145354391048378370678184655509784105649922693834774459461898133289006201093240507416159993058706535408171937450615873369021790644904675361677440590818050710901935875448960 (-1387354552480839799491303/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379258238479089349512490465307060211809239028414065770939688033099757978908600999384976246905241376687823321437089462721536974306917145756313536610706474600123835046366025662577962620822379553836018800641527142755234812909326552600160871749857541 (-1387540337876693889514317/356500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3362383239093872523063353606744453291435541569552536009679787883577975481939672015377633623145111021764315362352648718706134287202598427189585977213204394731239200659783000311261982347620820639928546330762197464620483423294747499672284997407813893 (-1380611371231388919359433/356500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379409649291191907171593877192277429971005787425474849846444668488769781193073686664343565343346766598251589489643689115431611799561990317915565510147180818410644522504146420839917913726936872241628778833020180228503196726129126286507361787478146 (-173450315436706102524393/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379184916367259097627806951044346960286580139872459820764586121270519359601496422893821544009293319188665751853456831781317271864535522438007361823662109847579336666454355967178451495285539897962009467835501088517748461300286473681364297668722818 (-138751021156214347612179/35650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3362231151061554273459058332584742178490716723467294445319742040628526159818639371184786828072856762125611933942043266341276264266005262856436108797008974533071845924433882158334869491030966843630347630006717214735659018339799163506871471139795207 (-345137234436078590997903/89125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3379425199309225087046592629433601429539188187534862610638316092965829931792446506436101835272998948843438222853768766269156669472527164427335024626869559586398981635224059405685684231271756861045915770271809735886207052350523286861749676020674824 (-138760889312610266231883/35650000000000000000000:ℚ) true))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (253/80:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤97) (j : Fin n) :
    Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
  decide +kernel

private theorem supportThrough97 : ∀ j : Fin 33,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP507D160N64 (507/347:ℚ) := by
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
  by_cases h97 : j.val<97
  · let offset : Fin 33 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough97 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 97 9 4 :=
  .split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3377101786983337103788726921038088558967749623137018694232623038885024048994640224855445933309029806457765563266008351160922061844605317230650172614043826186773846498304940779508577303574245758013932276491608653741737714814396051370732840068468865 (-693327450340467532293957/178250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3378567734328246963313284916114376517578603924855649902135141704556116145300822338499385496535136975210110441105398815986320624609980563739770572527669469422044443360933522453077464519148064714386569805113926600630615970112006193804900401464824066 (-1387256832822168106660379/356500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379422386240635964360653529418627334768081596490632577065093086318908734617178010201005622526772898230917727095251305469690842091187625951734693488998267155954160044921754005812194575279572784872669186942207805415106425349176155919919082131763459 (-69380386887562972961863/17825000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3378994200735706082161240774824770309448106548502367957715827156856322083912933344759474155616189305482665232675416623247228650019640694452077653605267299304231005065340745785358769921827491767077206793054778786935478837922985273820077437144608896 (-1387431899739431885591109/356500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 97 9 4 :=
  .leaf (decodeClippedLeaf 16 3379370370518673165640240673610386863572589194935365283986551464506298839114132022506255902410740307905625700537868628004042942519141061696783841622476320603027200560822690161635748998881971500001611196357352844702894749357992796129838332806770949 (-346896596266615567646259/89125000000000000000000:ℚ) true)

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 97 9 4 :=
  .split 2 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 97 9 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3379194788154251395167579725738383743271052997338479966065603263487583952879354636966004899494172318378933860712129371160682606791807338255403393569181626930599171243350181240542058750833171771766232754666545872055157940565317057664324380691083521 (-10839955204202982688487/2785156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3378805777234114667995637181525393439461157560665356572364663728974026375128145354391048378370678184655509784105649922693834774459461898133289006201093240507416159993058706535408171937450615873369021790644904675361677440590818050710901935875448960 (-1387354552480839799491303/356500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3379258238479089349512490465307060211809239028414065770939688033099757978908600999384976246905241376687823321437089462721536974306917145756313536610706474600123835046366025662577962620822379553836018800641527142755234812909326552600160871749857541 (-1387540337876693889514317/356500000000000000000000:ℚ) true))

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 97 9 4 :=
  .split 1 false packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 97 9 4 :=
  .leaf (decodeClippedLeaf 16 3362383239093872523063353606744453291435541569552536009679787883577975481939672015377633623145111021764315362352648718706134287202598427189585977213204394731239200659783000311261982347620820639928546330762197464620483423294747499672284997407813893 (-1380611371231388919359433/356500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 97 9 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 97 9 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3379409649291191907171593877192277429971005787425474849846444668488769781193073686664343565343346766598251589489643689115431611799561990317915565510147180818410644522504146420839917913726936872241628778833020180228503196726129126286507361787478146 (-173450315436706102524393/44562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3379184916367259097627806951044346960286580139872459820764586121270519359601496422893821544009293319188665751853456831781317271864535522438007361823662109847579336666454355967178451495285539897962009467835501088517748461300286473681364297668722818 (-138751021156214347612179/35650000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3362231151061554273459058332584742178490716723467294445319742040628526159818639371184786828072856762125611933942043266341276264266005262856436108797008974533071845924433882158334869491030966843630347630006717214735659018339799163506871471139795207 (-345137234436078590997903/89125000000000000000000:ℚ) true))

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 97 9 4 :=
  .split 0 true packedTree6_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 97 9 4 :=
  .leaf (decodeClippedLeaf 16 3379425199309225087046592629433601429539188187534862610638316092965829931792446506436101835272998948843438222853768766269156669472527164427335024626869559586398981635224059405685684231271756861045915770271809735886207052350523286861749676020674824 (-138760889312610266231883/35650000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 97 9 4 :=
  .split 1 true packedTree8_packet0 packedTree9_packet0

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree9OK_packet0⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree10_packet0 from rfl]
  exact packedTree10OK_packet0

private theorem numeric310Signed323BoxG15S10Grouped4Support16 (p : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(253/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (253/80:ℚ) (507/160:ℚ) (507/347:ℚ) supportGrid310SharedP507D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP507D160N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Signed323BoxG15S10Grouped4Support16 (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet0.core.signs i (model_packet0.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9222434667/3921500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((81904297/71300000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12450515990653/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)=(12450515990653/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(1415364768719/1000000000000 : ℝ) := by
    change (1:ℝ)+(((2450515990653/10000000000000:ℚ):ℚ):ℝ)+(((1703131696537/10000000000000:ℚ):ℚ):ℝ)=(1415364768719/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (253/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12450515990653/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(253/80:ℚ)) ⟨12450515990653, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1415364768719/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(253/80:ℚ)) ⟨1415364768719, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S10Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def gridExponents310SharedP127D40N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114249074312, 10114249074315), (10228906074487, 10228906074490), (10343969302308, 10343969302311),
  (10459437079559, 10459437079562), (10575307747641, 10575307747644), (10691579667199, 10691579667202), (10808251217751, 10808251217754),
  (10925320797337, 10925320797340), (11042786822172, 11042786822175), (11160647726304, 11160647726307), (11278901961290, 11278901961293),
  (11397547995876, 11397547995879), (11516584315678, 11516584315681), (11636009422886, 11636009422889), (11755821835962, 11755821835965),
  (11876020089349, 11876020089352), (11996602733195, 11996602733198), (12117568333071, 12117568333074), (12238915469706, 12238915469709),
  (12360642738722, 12360642738725), (12482748750380, 12482748750383), (12605232129332, 12605232129335), (12728091514369, 12728091514372),
  (12851325558194, 12851325558197), (12974932927179, 12974932927182), (13098912301143, 13098912301146), (13223262373130, 13223262373133),
  (13347981849190, 13347981849193), (13473069448167, 13473069448170), (13598523901494, 13598523901497), (13724343952987, 13724343952990),
  (13850528358648, 13850528358651), (13977075886475, 13977075886478), (14103985316265, 14103985316268), (14231255439436, 14231255439439),
  (14358885058842, 14358885058845), (14486872988595, 14486872988598), (14615218053893, 14615218053896), (14743919090850, 14743919090853),
  (14872974946330, 14872974946333), (15002384477784, 15002384477787), (15132146553087, 15132146553090), (15262260050390, 15262260050393),
  (15392723857959, 15392723857962), (15523536874031, 15523536874034), (15654698006664, 15654698006667), (15786206173595, 15786206173598),
  (15918060302100, 15918060302103), (16050259328853, 16050259328856), (16182802199795, 16182802199798), (16315687870000, 16315687870003),
  (16448915303543, 16448915303546), (16582483473377, 16582483473380), (16716391361203, 16716391361206), (16850637957354, 16850637957357),
  (16985222260669, 16985222260672), (17120143278381, 17120143278384), (17255400025995, 17255400025998), (17390991527183, 17390991527186),
  (17526916813664, 17526916813667), (17663174925104, 17663174925107), (17799764909001, 17799764909004), (17936685820587, 17936685820590),
  (18073936722719, 18073936722722), (18211516685785, 18211516685788), (18349424787595, 18349424787598), (18487660113295, 18487660113298),
  (18626221755262, 18626221755265), (18765108813016, 18765108813019), (18904320393124, 18904320393127), (19043855609112, 19043855609115),
  (19183713581374, 19183713581377), (19323893437089, 19323893437092), (19464394310129, 19464394310132), (19605215340979, 19605215340982),
  (19746355676652, 19746355676655), (19887814470609, 19887814470612), (20029590882679, 20029590882682), (20171684078980, 20171684078983),
  (20314093231841, 20314093231844), (20456817519727, 20456817519730), (20599856127164, 20599856127167), (20743208244666, 20743208244669),
  (20886873068661, 20886873068664), (21030849801424, 21030849801427), (21175137651004, 21175137651007), (21319735831154, 21319735831157),
  (21464643561267, 21464643561270), (21609860066311, 21609860066314), (21755384576756, 21755384576759), (21901216328519, 21901216328522),
  (22047354562893, 22047354562896), (22193798526492, 22193798526495), (22340547471183, 22340547471186), (22487600654030, 22487600654033),
  (22634957337235, 22634957337238), (22782616788076, 22782616788079), (22930578278854, 22930578278857), (23078841086834, 23078841086837),
  (23227404494189, 23227404494192), (23376267787948, 23376267787951), (23525430259938, 23525430259941), (23674891206734, 23674891206737),
  (23824649929607, 23824649929610), (23974705734470, 23974705734473), (24125057931830, 24125057931833), (24275705836735, 24275705836738),
  (24426648768730, 24426648768733), (24577886051802, 24577886051805), (24729417014337, 24729417014340), (24881240989072, 24881240989075),
  (25033357313047, 25033357313050), (25185765327562, 25185765327565), (25338464378132, 25338464378135), (25491453814437, 25491453814440),
  (25644732990288, 25644732990291), (25798301263577, 25798301263580), (25952157996234, 25952157996237), (26106302554193, 26106302554196),
  (26260734307341, 26260734307344), (26415452629484, 26415452629487), (26570456898305, 26570456898308), (26725746495324, 26725746495327),
  (26881320805860, 26881320805863), (27037179218994, 27037179218997), (27193321127526, 27193321127529), (27349745927945, 27349745927948),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP127D40N128[i.val]!⟩

private theorem supportGridValid310SharedP127D40N128 : supportGrid310SharedP127D40N128.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords_packet1 : Array ℕ := #[406207577946153990257002222373118554663239401828367631963978389756904943943608477533253066311889151148347630234154671575462829630060451234795947150145674125009435223587686266161873108630298693478498958401072044036742676888063195537415979920233527688524232281169451666110568349290347649931035698486132246672011739968419846043902053792816014443132418583660896715530568970659290711345033982125207956529157869685914328,
  884011364896544409697258007156472003471474114257310145682166646203322037849775232754534140579934929567901293787262325785021394670100255152518417539643195439217290773529596443487892454712062716849315491845542882203115269509625461379916541733588869530893338079707634513926144897487745515723503221785513236100874151808571459641541334286122611793410440845575443204294524597462182219469790110194873557641518688049905263,
  953921374201555703608921091385029317278386393723067546566749296801451818055892134016760553948463235205357030499272237007037412755837680292519934263272685411867168866103114684083546105901797867503020228111260572351936358110636492354206070518922656949512644882008932505289570290823353456146591459211777509265413494493701071611171901845981975484671814529002666618181500867473130322548914719935144842228176300802425185,
  955883162393215826036556321630676839859962731671417762368553270262202360643261665745072520216859160836684929240446793179378454096346453346078431145468965533096277650430750134160051081753828961217952868111262278455697998097260597842011587308397809282780301268052863094842931154869828199659327904880353349630111380269644354685552967083978396957638322357664537292689732843504815476178661544609058970442310910328146443,
  420079429633020257838301320153871978213212153955076720304317704650659026784396263547300630341220132099710912885550089075415783088967354795314111270319363834414833049829626635132205702375873481511340309422213677957728659277177121499604876440924348407682157082910712649927459869988610892625919232815981322337971061169031899525721425401524548130264687601589512515602201568954002626967607656703671301564756849091879574,
  422219909033544417272236628716693915148266697197007024165455437697831221322836125688970950291694849671171569289485700614549812528348456617620449295523965865050821458233734535839922848351000166256457968321037765109604773061301446915567422843870768521215486494902273885848639899798821488670204542355690820441926182395814890194237144584475583823922372159332244683781477579026244664082832030073652285656100241137814459,
  19399845963416878041742310689131295604870908415944088535277880483549743744752273505855440628532032885469]

private def model_packet1 : ClippedChartReplay 128 100 14 4 where
  core := ⟨⟨(602896791/523900000:ℚ),(6145736991/2619500000:ℚ),(877/1250:ℚ),(2445134774363/10000000000000:ℚ),(1698818409521/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N128 (by decide) (127/87:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(482540871/625000000000:ℚ),(24124519/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2168759401/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996627562941/10000000000000:ℚ),(3854977931/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996627562941/10000000000000:ℚ),(3854977931/625000000000:ℚ),(24124519/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2168759401/625000000000:ℚ),(482087291/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996629549801/5000000000000:ℚ),(1927287421/312500000000:ℚ),(481419601/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996629549801/5000000000000:ℚ),(722344127/62500000000:ℚ),(24124519/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996629549801/5000000000000:ℚ),(1927287421/312500000000:ℚ),(481419601/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969814801497/10000000000000:ℚ),(17261358653/625000000000:ℚ),(4333444099/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34490484767/1250000000000:ℚ),(-12909760933/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398795170663/400000000000:ℚ),(34490484767/1250000000000:ℚ),(107530289/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(107530289/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1987988996371/2000000000000:ℚ),(34490484767/1250000000000:ℚ),(855887407/31250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9715059027/625000000000:ℚ),(30106803/1953125000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(305826279/2000000000000:ℚ),(305826279/2000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩],![⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(6875489261/5000000000000:ℚ),(6875489261/5000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩,⟨(49463221/4000000000:ℚ),(49463221/4000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 100 14 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3389468010453083741765319529640333337557353800061230685362845783868398574990907540943745218634046542672188085783035475965498600563272301755943788886415881585981170590113061676080015402236014492347109615550679179106117094112537014289202234501976193 (-10226208322292587904511201/2619500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3389730277005132676098829733044974528485899993414154340750818047206870756975752767006150696019990957142357740422746178046925327780765107601616618177559789863597361515906783532093956658555979373438598328572411086244272236295197738715203702825455874 (-1022699982508375200820589/261950000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3389810709929229652937244391080551687396324708540407330724893861656915039925847236457740005998254581819800130014843103990263239992120704211581255990866291097441299242495139175512559111713707620653293122290782904663027502654655184165719495852757123 (-1278405300554000989026957/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390097512690637848244013905017015397710713740773665785624669665217049734157496051276730404515300420936471762106203871220485846357037072581639599465076289971030622447266836975137956248365583778733342414513982854324346359375107715929491750315135237 (-5114053924675463280715713/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382500326074694497199301080312519897056670761710794616753729881429473509663002214182993845564572348145544445942901668253160669747240962364997542822042526373343394930100458670568159725650206497566214256187803148069528370976878772077223128224780416 (-2041037321140234117235391/523900000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3389776432167535595346327017315293123472582507971077966305694224705380836375785236184389698513287962225490917982825143804063402260258338510025352833640830310355665523420532197916311155044771249995361319152679832053414698675616978154293946582401152 (-1278392376335812998786813/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390048283990332352067749276550815433127534168711182967804534374052185105027276206513743653191120542696028006087070593597642551055026681096043837604293905353769930059194838369537099435807463778379624178695743290683369792532871876714857654992539913 (-10227959017775411280002669/2619500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3390119834910828649766283601776489735023962818020312113411597579471220566831389621781251631272326181761188604531461020504060506926885592616336086040891143236909065884088311344838363449648889876214242104830016544621092554870537354052049918712647937 (-10228175192786005077224779/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389800864189168542598823867956534596679309653961959574577786338694219869322550860259429914749697005354376334240812428426255570052728929003227494121287424933306872209270759805404477153758911673394197104901602446389358143558477588964679665196155008 (-5113606357791939945022401/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390148069784443437885276742522899253500719729442164076551340180015367005929874087389248150190973553516344782164903416883953944134275380868594015134080184714199666829371741707665855837792587339842915357033376594813183377278384724460048267209380105 (-10228260188613484017477589/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3376197229150426615070617513395907578244242321405709273166978038069028628180972751104332432347935202541530422494533676420156825958860178866997435862682618268323884834338099984149232610002923551307643118314956854039273399920183289725518860183703817 (-10186169732590981628440131/2619500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390179404242891610369849923515909684413631502528032847915801123637732885955652546702462523162867016813476787728476370134848999966940343756360622629350269552629005595968601889748163137844144630967642614529150994322935165002996162970639095662518402 (-255708868106336772311049/65487500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390082718033614958509123427688320835670946964770814108538359219739176690284846317573163443353878235589423510502982588753753751390702390070798382979660936434459272422902584268489139826180264655983426691418182326252424916138340366559800009713963138 (-1278507880056397508341773/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3374555777581889259513311401056697615044270109120684360381456903244650034541889170978939431592372722789904553050913876660103671082051954400493783921279799746348887579842890331588546840599048549106231518080997820434668329466286617227196040604324108 (-10181217585559512935988891/2619500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3389618066824754694428291222468799431926658915248604401467172785229980443986120033406806478836666179783290274443756282489919153878175655152643299461350054839588850228602522139272812722359497718088862407672055032974437551581448139915567504054587661 (-5113330579593023087010923/1309750000000000000000000:ℚ) true))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (507/160:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤100) (j : Fin n) :
    Fin 100 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough100 : ∀ j : Fin 36,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP127D40N128 (127/87:ℚ) := by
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
  by_cases h100 : j.val<100
  · let offset : Fin 36 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough100 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 100 14 4 :=
  .leaf (decodeClippedLeaf 16 3389468010453083741765319529640333337557353800061230685362845783868398574990907540943745218634046542672188085783035475965498600563272301755943788886415881585981170590113061676080015402236014492347109615550679179106117094112537014289202234501976193 (-10226208322292587904511201/2619500000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 100 14 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3389730277005132676098829733044974528485899993414154340750818047206870756975752767006150696019990957142357740422746178046925327780765107601616618177559789863597361515906783532093956658555979373438598328572411086244272236295197738715203702825455874 (-1022699982508375200820589/261950000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3389810709929229652937244391080551687396324708540407330724893861656915039925847236457740005998254581819800130014843103990263239992120704211581255990866291097441299242495139175512559111713707620653293122290782904663027502654655184165719495852757123 (-1278405300554000989026957/327437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390097512690637848244013905017015397710713740773665785624669665217049734157496051276730404515300420936471762106203871220485846357037072581639599465076289971030622447266836975137956248365583778733342414513982854324346359375107715929491750315135237 (-5114053924675463280715713/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382500326074694497199301080312519897056670761710794616753729881429473509663002214182993845564572348145544445942901668253160669747240962364997542822042526373343394930100458670568159725650206497566214256187803148069528370976878772077223128224780416 (-2041037321140234117235391/523900000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 100 14 4 :=
  .split 0 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 100 14 4 :=
  .leaf (decodeClippedLeaf 16 3389776432167535595346327017315293123472582507971077966305694224705380836375785236184389698513287962225490917982825143804063402260258338510025352833640830310355665523420532197916311155044771249995361319152679832053414698675616978154293946582401152 (-1278392376335812998786813/327437500000000000000000:ℚ) true)

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 100 14 4 :=
  .split 0 false packedTree2_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 100 14 4 :=
  .leaf (decodeClippedLeaf 16 3390048283990332352067749276550815433127534168711182967804534374052185105027276206513743653191120542696028006087070593597642551055026681096043837604293905353769930059194838369537099435807463778379624178695743290683369792532871876714857654992539913 (-10227959017775411280002669/2619500000000000000000000:ℚ) true)

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 100 14 4 :=
  .split 2 false packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 100 14 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3390119834910828649766283601776489735023962818020312113411597579471220566831389621781251631272326181761188604531461020504060506926885592616336086040891143236909065884088311344838363449648889876214242104830016544621092554870537354052049918712647937 (-10228175192786005077224779/2619500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3389800864189168542598823867956534596679309653961959574577786338694219869322550860259429914749697005354376334240812428426255570052728929003227494121287424933306872209270759805404477153758911673394197104901602446389358143558477588964679665196155008 (-5113606357791939945022401/1309750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3390148069784443437885276742522899253500719729442164076551340180015367005929874087389248150190973553516344782164903416883953944134275380868594015134080184714199666829371741707665855837792587339842915357033376594813183377278384724460048267209380105 (-10228260188613484017477589/2619500000000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 100 14 4 :=
  .split 1 false packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 100 14 4 :=
  .leaf (decodeClippedLeaf 16 3376197229150426615070617513395907578244242321405709273166978038069028628180972751104332432347935202541530422494533676420156825958860178866997435862682618268323884834338099984149232610002923551307643118314956854039273399920183289725518860183703817 (-10186169732590981628440131/2619500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 100 14 4 :=
  .split 2 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet0 : ClippedChartTree 100 14 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3390179404242891610369849923515909684413631502528032847915801123637732885955652546702462523162867016813476787728476370134848999966940343756360622629350269552629005595968601889748163137844144630967642614529150994322935165002996162970639095662518402 (-255708868106336772311049/65487500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3390082718033614958509123427688320835670946964770814108538359219739176690284846317573163443353878235589423510502982588753753751390702390070798382979660936434459272422902584268489139826180264655983426691418182326252424916138340366559800009713963138 (-1278507880056397508341773/327437500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3374555777581889259513311401056697615044270109120684360381456903244650034541889170978939431592372722789904553050913876660103671082051954400493783921279799746348887579842890331588546840599048549106231518080997820434668329466286617227196040604324108 (-10181217585559512935988891/2619500000000000000000000:ℚ) true))

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 100 14 4 :=
  .split 0 true packedTree10_packet1 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 100 14 4 :=
  .leaf (decodeClippedLeaf 16 3389618066824754694428291222468799431926658915248604401467172785229980443986120033406806478836666179783290274443756282489919153878175655152643299461350054839588850228602522139272812722359497718088862407672055032974437551581448139915567504054587661 (-5113330579593023087010923/1309750000000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 100 14 4 :=
  .split 1 true packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree14_packet0 from rfl]
  exact packedTree14OK_packet0

private theorem numeric310Signed323BoxG15S11Grouped4Support16 (p : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(507/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (507/160:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Signed323BoxG15S11Grouped4Support16 (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet1.core.signs i (model_packet1.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((6145736991/2619500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((602896791/523900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12445134774363/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)=(12445134774363/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(3535988295971/2500000000000 : ℝ) := by
    change (1:ℝ)+(((2445134774363/10000000000000:ℚ):ℚ):ℝ)+(((1698818409521/10000000000000:ℚ):ℚ):ℝ)=(3535988295971/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (507/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12445134774363/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(507/160:ℚ)) ⟨12445134774363, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3535988295971/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(507/160:ℚ)) ⟨3535988295971, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S11Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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

private def gridExponents310SharedP509D160N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228697150141, 10228697150144), (10459013079685, 10459013079688), (10690934458853, 10690934458856),
  (10924448265647, 10924448265650), (11159541774312, 11159541774315), (11396202544380, 11396202544383), (11634418410277, 11634418410280),
  (11874177471452, 11874177471455), (12115468082989, 12115468082992), (12358278846678, 12358278846681), (12602598602513, 12602598602516),
  (12848416420597, 12848416420600), (13095721593418, 13095721593421), (13344503628493, 13344503628496), (13594752241332, 13594752241335),
  (13846457348730, 13846457348733), (14099609062356, 14099609062359), (14354197682616, 14354197682619), (14610213692787, 14610213692790),
  (14867647753402, 14867647753405), (15126490696872, 15126490696875), (15386733522332, 15386733522335), (15648367390699, 15648367390702),
  (15911383619935, 15911383619938), (16175773680498, 16175773680501), (16441529190974, 16441529190977), (16708641913885, 16708641913888),
  (16977103751659, 16977103751662), (17246906742753, 17246906742756), (17518043057925, 17518043057928), (17790504996654, 17790504996657),
  (18064284983680, 18064284983683), (18339375565684, 18339375565687), (18615769408084, 18615769408087), (18893459291950, 18893459291953),
  (19172438111023, 19172438111026), (19452698868851, 19452698868854), (19734234676015, 19734234676018), (20017038747456, 20017038747459),
  (20301104399896, 20301104399899), (20586425049345, 20586425049348), (20872994208689, 20872994208692), (21160805485366, 21160805485369),
  (21449852579114, 21449852579117), (21740129279791, 21740129279794), (22031629465275, 22031629465278), (22324347099421, 22324347099424),
  (22618276230090, 22618276230093), (22913410987238, 22913410987241), (23209745581068, 23209745581071), (23507274300235, 23507274300238),
  (23805991510108, 23805991510111), (24105891651088, 24105891651091), (24406969236973, 24406969236976), (24709218853377, 24709218853380),
  (25012635156187, 25012635156190), (25317212870078, 25317212870081), (25622946787064, 25622946787067), (25929831765089, 25929831765092),
  (26237862726666, 26237862726669), (26547034657549, 26547034657552), (26857342605445, 26857342605448), (27168781678763, 27168781678766),
  (27481347045396, 27481347045399)
]

private def supportGrid310SharedP509D160N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP509D160N64[i.val]!⟩

private theorem supportGridValid310SharedP509D160N64 : supportGrid310SharedP509D160N64.Valid (509/349:ℚ) (509/349:ℚ) := by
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

private def supportWords_packet2 : Array ℕ := #[948095554954069740487309578266517685088123508941612432808865647083281315122635565297509497482919444414496444315770635224934004896368364794516798520961081297876798220675207424640966144616553976379681540476607296211011681295814500284528589421432947266316907920154709017339738847363565861443458356378429227260823982057025518773763693332685399355854071723853375605426313459285617236801374140312190780912727544733500324,
  894708988229074436445222534077234133541289454106277204217993222188409654675623839381589769663046740669887451988807065997086478015162302309584847580586672443911593131604253824127621078428766623021566515880289541330504303987453740092225435579164285677766459553445226211759697733954909002351838206111100883083321833306983581287793799211495779715314129461393535056504755635768815567837370453718400167589306149116723343,
  946265831115093211286917225080293051873379864587804444298522860242229852314243282805811086902914815061252769389191145665733151870960628782530460110512353221083275839326058526824266272382282075360729763755796031191146458126868585330966945272372314754327022249983194019113526805071523772599940515348829116405687441396705051770187713742174105925714611550010691581585278966772315324733729081342573614359052466466026894,
  421723732939978668203521428057919948931011407852935804297854910162670378591337364077818169915610841659614924906259763941807512068846000244150208602258013945173390679297273578872876955308019221297842391612253507030208665420342591683607964828460909692109521119224218742660559240505368149830910563340190894851725112548271994822519868644088555449546753396670055691810437918363749454547126637924188290583345384317631928,
  973343067363040063063433834504173931103985694745062032554218555171876175173853738054000079288405511245005501678664619660800068129475944105205238721020077507741355706234821381339872537728760864956781413594507532398181022003784462468355401104309313692312635746500533844824488013634459545469197918064353383681811713992583755743741150551086356909536909921274204663769677744654337843678121058824427926390685703429980787,
  943650029447340595044731394906269514103704260130736174766119333397352880612541439060718335572836193301213751153943084888981139083414937462117055474818551366603610164304903307087611907153495623553570562121287234632547101159356979659291576092129544276137555854103594101287604992149198946089035464860670826368751487607612089441959481607220458581017974249186794661024992325395251200076615319226187032022694272684642405,
  862434785144985241709212954716274738261112693320607186411267275299043353927261563678967550053264739448807108905379916633624104698034045240170372760147577629963784721998774856270550644555587640399354568036825393573759505377479930541212574097733076896661839581207262087441017998871677144824561827364848794748010914064507770463830275267370331237594278617851250726599339369976906239875740524497162324264831007637212287,
  12355951765529777384078125607036900959550205895052251868484396419179225258297106707453294265695858538185343437814177502131633978758708427852608587942585948891102978355408314258161171704017777718344716851546847597603886206881955165710716518261586264205363232883780637492555471005677401495908445272330851737629724]

private def model_packet2 : ClippedChartReplay 64 124 13 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP509D160N64 (by decide) (509/349:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(236658973/312500000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(7122391359/625000000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(999667352899/1000000000000:ℚ),(3799788957/625000000000:ℚ),(236634613/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(3783027/5000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2498337731647/2500000000000:ℚ),(1899699053/312500000000:ℚ),(3796262479/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3414576447/125000000000:ℚ),(-25603516713/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(1502861833/10000000000000:ℚ),(1502861833/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(91/600:ℚ),(91/600:ℚ),(91/600:ℚ),(0:ℚ),(91/600:ℚ),(91/600:ℚ),(-401/600:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 124 13 4 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3399359593113358575741424639826411149104398719368464988806319600372986792976603161546116907594938004719308692744632011981980405384811268030739701411893713218289450272918286934563720744324488208068701388696639608727734753349868678896387509142143105 (-1541442149269088380658583/393700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3400824342299424826162612681708598377323959348854170221728528902717479751013478578086113870006665557704103804095962208259828336000265656525472651408124675250896271320250866374594843091417368090046796943384750830295195309337362219017391814416695554 (-7710531487882653419396853/1968500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400812256523265189296057264651677106300490097606408580694280609517527585212923219595263394386119005620362874215907491460506655746632763550138532481559986047438407807050225048989327751612108744231815141897975884802646169569207463410283801930715396 (-1542100809995865203015817/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400800665638801982178819793907673039622351144314758111491626231833477215431832174958000045062076693489888851698827727505320509330823965234660637136183708938310109685531673421029561701538916462875434112007740075563699151935569375741776007623430406 (-12047621670157409274027/3075781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400482867029053646798989878174374184197383373021181916617999361225661201790671285159840076275650192151474666720612974675727630968278179912541363296863253896177780126628682547182362436706201257405120358049042920794874606564047179423752355312128262 (-1541951448373752394838723/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393405160412522321874377503839564017578317977971463138248366609170539468073591906332498124233638091578566348799837851616987829112448587610868130957851708119461763510894238417594039596319123800368175476405657721342034876456159762954200864421879936 (-384685526338058718015717/98425000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3400777067118973574543062649260485049603096075148341248737803822487678388364129636164658636344624225503894015367666722096052286532711602072928810243542567982164632275179608250302155648955480478992714409393445077657870110142733451197811935597174912 (-154208484672436313282199/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400791913869858845314251159175448674395237097317304230802410892735844795602201946912209498801052780266088471690683745135741421811122674519937028683569003961117853643498422314577282602659243652912430039314842626404851777913427513340278435155104009 (-771045821105987232578739/196850000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400775921053992589891050544117561983250206636952643045072811141459946088256713447966041389073523115444009028378945033460835257775898027892773871699440171535933270174243147142337942569623722129563981845077977678392204154966998324805811731520114945 (-1542084355494308150955933/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400507351144549414031274242583598447140742502843746921219221311985748857038359807677713938492852019527655508599272521576801775912260457654982431768687007067046134514793313633626706299615440956030724489923713089873677953083604028574962205345632384 (-1541962561317047995016133/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400847992913116845444228491579823863570830504175486716442710577284999444771272271149346149945935440195690309527070057737602297254573419388408005190256261594497790432725996276751076611226749733712673868909459331456348125092116462659458464865669385 (-1542117019584191763327363/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3385268567894663443783852453701510638338535137532374734527252446528935989059669381108434895712079370065478396049979842978774901271794754732527721803418282664100512050557374437731438437789818905413833676906268377968665079342045693510613409311838473 (-307010503094928793529103/78740000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399065184647988309007667056505371395071566081088036734700974529375743147955747760774358985802386325387930219489684986139819617302241849662210949184728980582667966604240446047771798238526429937333065747313220290099707092853474921461228324249387138 (-1541308625455115238803553/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398710164973300351189525904898508402365598629074766689917205165616518419139535351086633505924410942407985828079524984082573752788771383804447973847585610426130729442116545369304607924289566040661569275443437345217830414668554225236233733410742402 (-154114764160897791186921/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400872346793955732074612774911511789133463746226836300830285248747740639579854067527613882138773758342349013692136545195003458211365084816219872263286040383541369628744230249559494674451519430521952967901780243207389403637754178001648075967074434 (-1542128073229164371214723/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382488943565682747315297222957198833599976183360139205217628920334859083264629966079914818762499794145965816902589544347427949859825948468950928775167590620197649019345216460070172004238254899874116743940954507682256565283177588075791381668372610 (-383448026463370097465349/98425000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3400123810080002467311189727931101387064555242479169581690136870717404107594003088025167407628460361526830011917090054264062983855889615971597931431827297653413954477629774788608040652381003437101529943508199255291576753902051025311030044967653644 (-19272357921258900420993/4921250000000000000000:ℚ) true))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet2.capPower j) (model_packet2.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex_packet2 {n : ℕ} (start : ℕ) (bound : start+n≤124) (j : Fin n) :
    Fin 124 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet2 : ∀ j : Fin 64,((model_packet2.core.support (supportIndex_packet2 0 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem supportThrough124 : ∀ j : Fin 60,((model_packet2.core.support (supportIndex_packet2 64 (by decide) j)).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet2.core.support j).witness).Valid supportGrid310SharedP509D160N64 (509/349:ℚ) := by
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
  by_cases h124 : j.val<124
  · let offset : Fin 60 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet2 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough124 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet2 : ClippedChartTree 124 13 4 :=
  .leaf (decodeClippedLeaf 16 3399359593113358575741424639826411149104398719368464988806319600372986792976603161546116907594938004719308692744632011981980405384811268030739701411893713218289450272918286934563720744324488208068701388696639608727734753349868678896387509142143105 (-1541442149269088380658583/393700000000000000000000:ℚ) true)

private theorem packedTree0OK_packet2 : packedTree0_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet2 : ClippedChartTree 124 13 4 :=
  .leaf (decodeClippedLeaf 16 3400824342299424826162612681708598377323959348854170221728528902717479751013478578086113870006665557704103804095962208259828336000265656525472651408124675250896271320250866374594843091417368090046796943384750830295195309337362219017391814416695554 (-7710531487882653419396853/1968500000000000000000000:ℚ) true)

private theorem packedTree1OK_packet2 : packedTree1_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet2 : ClippedChartTree 124 13 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3400812256523265189296057264651677106300490097606408580694280609517527585212923219595263394386119005620362874215907491460506655746632763550138532481559986047438407807050225048989327751612108744231815141897975884802646169569207463410283801930715396 (-1542100809995865203015817/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400800665638801982178819793907673039622351144314758111491626231833477215431832174958000045062076693489888851698827727505320509330823965234660637136183708938310109685531673421029561701538916462875434112007740075563699151935569375741776007623430406 (-12047621670157409274027/3075781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400482867029053646798989878174374184197383373021181916617999361225661201790671285159840076275650192151474666720612974675727630968278179912541363296863253896177780126628682547182362436706201257405120358049042920794874606564047179423752355312128262 (-1541951448373752394838723/393700000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3393405160412522321874377503839564017578317977971463138248366609170539468073591906332498124233638091578566348799837851616987829112448587610868130957851708119461763510894238417594039596319123800368175476405657721342034876456159762954200864421879936 (-384685526338058718015717/98425000000000000000000:ℚ) true))

private theorem packedTree2OK_packet2 : packedTree2_packet2.check model_packet2 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet2 : ClippedChartTree 124 13 4 :=
  .split 1 false packedTree1_packet2 packedTree2_packet2

private theorem packedTree3OK_packet2 : packedTree3_packet2.check model_packet2 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet2,packedTree2OK_packet2⟩

private def packedTree4_packet2 : ClippedChartTree 124 13 4 :=
  .split 0 false packedTree0_packet2 packedTree3_packet2

private theorem packedTree4OK_packet2 : packedTree4_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet2,packedTree3OK_packet2⟩

private def packedTree5_packet2 : ClippedChartTree 124 13 4 :=
  .leaf (decodeClippedLeaf 16 3400777067118973574543062649260485049603096075148341248737803822487678388364129636164658636344624225503894015367666722096052286532711602072928810243542567982164632275179608250302155648955480478992714409393445077657870110142733451197811935597174912 (-154208484672436313282199/39370000000000000000000:ℚ) true)

private theorem packedTree5OK_packet2 : packedTree5_packet2.check model_packet2 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6_packet2 : ClippedChartTree 124 13 4 :=
  .split 0 false packedTree4_packet2 packedTree5_packet2

private theorem packedTree6OK_packet2 : packedTree6_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet2,packedTree5OK_packet2⟩

private def packedTree7_packet2 : ClippedChartTree 124 13 4 :=
  .leaf (decodeClippedLeaf 16 3400791913869858845314251159175448674395237097317304230802410892735844795602201946912209498801052780266088471690683745135741421811122674519937028683569003961117853643498422314577282602659243652912430039314842626404851777913427513340278435155104009 (-771045821105987232578739/196850000000000000000000:ℚ) true)

private theorem packedTree7OK_packet2 : packedTree7_packet2.check model_packet2 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree8_packet2 : ClippedChartTree 124 13 4 :=
  .split 2 false packedTree6_packet2 packedTree7_packet2

private theorem packedTree8OK_packet2 : packedTree8_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet2,packedTree7OK_packet2⟩

private def packedTree9_packet2 : ClippedChartTree 124 13 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3400775921053992589891050544117561983250206636952643045072811141459946088256713447966041389073523115444009028378945033460835257775898027892773871699440171535933270174243147142337942569623722129563981845077977678392204154966998324805811731520114945 (-1542084355494308150955933/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3400507351144549414031274242583598447140742502843746921219221311985748857038359807677713938492852019527655508599272521576801775912260457654982431768687007067046134514793313633626706299615440956030724489923713089873677953083604028574962205345632384 (-1541962561317047995016133/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400847992913116845444228491579823863570830504175486716442710577284999444771272271149346149945935440195690309527070057737602297254573419388408005190256261594497790432725996276751076611226749733712673868909459331456348125092116462659458464865669385 (-1542117019584191763327363/393700000000000000000000:ℚ) true))

private theorem packedTree9OK_packet2 : packedTree9_packet2.check model_packet2 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree10_packet2 : ClippedChartTree 124 13 4 :=
  .split 1 false packedTree8_packet2 packedTree9_packet2

private theorem packedTree10OK_packet2 : packedTree10_packet2.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet2,packedTree9OK_packet2⟩

private def packedTree11_packet1 : ClippedChartTree 124 13 4 :=
  .leaf (decodeClippedLeaf 16 3385268567894663443783852453701510638338535137532374734527252446528935989059669381108434895712079370065478396049979842978774901271794754732527721803418282664100512050557374437731438437789818905413833676906268377968665079342045693510613409311838473 (-307010503094928793529103/78740000000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet2 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 124 13 4 :=
  .split 2 true packedTree10_packet2 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet2,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 124 13 4 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3399065184647988309007667056505371395071566081088036734700974529375743147955747760774358985802386325387930219489684986139819617302241849662210949184728980582667966604240446047771798238526429937333065747313220290099707092853474921461228324249387138 (-1541308625455115238803553/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398710164973300351189525904898508402365598629074766689917205165616518419139535351086633505924410942407985828079524984082573752788771383804447973847585610426130729442116545369304607924289566040661569275443437345217830414668554225236233733410742402 (-154114764160897791186921/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3400872346793955732074612774911511789133463746226836300830285248747740639579854067527613882138773758342349013692136545195003458211365084816219872263286040383541369628744230249559494674451519430521952967901780243207389403637754178001648075967074434 (-1542128073229164371214723/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3382488943565682747315297222957198833599976183360139205217628920334859083264629966079914818762499794145965816902589544347427949859825948468950928775167590620197649019345216460070172004238254899874116743940954507682256565283177588075791381668372610 (-383448026463370097465349/98425000000000000000000:ℚ) true))

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet2 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14_packet1 : ClippedChartTree 124 13 4 :=
  .split 0 true packedTree12_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet1,packedTree13OK_packet1⟩

private def packedTree15 : ClippedChartTree 124 13 4 :=
  .leaf (decodeClippedLeaf 16 3400123810080002467311189727931101387064555242479169581690136870717404107594003088025167407628460361526830011917090054264062983855889615971597931431827297653413954477629774788608040652381003437101529943508199255291576753902051025311030044967653644 (-19272357921258900420993/4921250000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.check model_packet2 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 124 13 4 :=
  .split 1 true packedTree14_packet1 packedTree15

private theorem packedTree16OK : packedTree16.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK⟩

private theorem tree_checked_packet2 : tree_packet2.check model_packet2 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet2=packedTree16 from rfl]
  exact packedTree16OK

private theorem numeric310Signed323BoxG15S12Grouped4Support16 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet2.core.parameters p X model_packet2.core.orders model_packet2.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (bank : ∀ j,(model_packet2.bank j).eval (chartPoint p X)≤(model_packet2.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet2.core.orders model_packet2.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet2.core p (127/40:ℚ) (509/160:ℚ) (509/349:ℚ) supportGrid310SharedP509D160N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP509D160N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet2,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Signed323BoxG15S12Grouped4Support16 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet2.core.parameters.k:ℝ) (model_packet2.core.parameters.A:ℝ)
      (model_packet2.core.parameters.d:ℝ) X model_packet2.core.orders model_packet2.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X model_packet2.core.signs i (model_packet2.core.orders i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X model_packet2.core.signs i (model_packet2.core.orders i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet2.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet2.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet2.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet2.core.parameters.firstTail:ℝ)+(model_packet2.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed323BoxG15S12Grouped4Support16 p hL hU X chart mainPos ?_ (signed310TailRanges ordered tails)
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
  (∀ (p K : ℝ) (hL : (249/80 : ℝ)≤p) (hU : p≤(499/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((291254637/257300000:ℚ):ℝ) ((3084356037/1286500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (499/160 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((1754323661/1546900000:ℚ):ℝ) ((18498477861/7734500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (253/80 : ℝ)≤p) (hU : p≤(507/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((81904297/71300000:ℚ):ℝ) ((9222434667/3921500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (507/160 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((602896791/523900000:ℚ):ℝ) ((6145736991/2619500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) ∧
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(509/160 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((453871553/393700000:ℚ):ℝ) ((4607388153/1968500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : ∀ i,signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 1)≤
      (((1/4:ℚ):ℚ):ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] i ((![![0,1,2],![1,0,2],![2,0,1]]) i 0))
    (hEscape : (-41/50 : ℝ)*X 2 1+(91/100 : ℝ)*averageOffDiagonal X≤0),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S2Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S3Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S10Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S11Grouped4Support16, @HlawkaSchatten.MiddlePrimal.physical310Signed323BoxG15S12Grouped4Support16⟩

#print axioms solution
