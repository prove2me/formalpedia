-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_2_part_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:51:47.071003+00:00
-- url     : https://prove2.me/submissions/6a6676db-5d68-44df-a7b4-9c075e816f20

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

namespace HlawkaSchatten.LinearCertificate





private theorem sound {m n : ℕ} (rows : Fin m → Row n) (weights : Fin m → ℚ)
    (limit : ℚ) (goal : Row n) (x : Fin n → ℝ)
    (hweights : ∀ i, 0 ≤ weights i)
    (hrows : ∀ i, (rows i).eval x ≤ ((rows i).bound : ℝ))
    (hlimit : ∀ j, |x j| ≤ (limit : ℝ))
    (hcertificate : certificateBound rows weights limit goal ≤ goal.bound) :
    goal.eval x ≤ (goal.bound : ℝ) := by
  let c := combined rows weights
  have heval : c.eval x = ∑ i, (weights i : ℝ)*(rows i).eval x := by
    change (∑ j, ((∑ i, weights i*(rows i).coefficient j : ℚ) : ℝ)*x j) = _
    push_cast
    calc
      _ = ∑ j, ∑ i, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := by
        simp only [Finset.sum_mul]
      _ = ∑ i, ∑ j, ((weights i : ℝ)*((rows i).coefficient j : ℝ))*x j := Finset.sum_comm
      _ = _ := by simp only [Row.eval,Finset.mul_sum,mul_assoc]
  have hc : c.eval x ≤ (c.bound : ℝ) := by
    rw [heval]
    change _ ≤ ((∑ i, weights i*(rows i).bound : ℚ) : ℝ)
    push_cast
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrows i)
      (show (0:ℝ) ≤ (weights i : ℝ) by exact_mod_cast hweights i)
  have hres (j : Fin n) :
      ((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j ≤
        (limit : ℝ)*(|goal.coefficient j-c.coefficient j| : ℚ) := by
    calc
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)*x j| := le_abs_self _
      _ = |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * |x j| := abs_mul _ _
      _ ≤ |((goal.coefficient j-c.coefficient j : ℚ) : ℝ)| * (limit : ℝ) :=
        mul_le_mul_of_nonneg_left (hlimit j) (abs_nonneg _)
      _ = _ := by push_cast; exact mul_comm ..
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hres j)
  rw [← Finset.mul_sum] at hsum
  unfold Row.eval at hc ⊢
  have hcast : ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ (goal.bound : ℝ) := by
    exact_mod_cast hcertificate
  change ((certificateBound rows weights limit goal : ℚ) : ℝ) ≤ _ at hcast
  unfold certificateBound at hcast
  change ((c.bound + limit*(∑ j, |goal.coefficient j-c.coefficient j|) : ℚ) : ℝ) ≤ _ at hcast
  push_cast at hcast hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
  linarith only [hc,hsum,hcast]


end HlawkaSchatten.LinearCertificate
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

/-- The `p`-norm vanishes iff the vector is zero. -/
private theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
private theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))


/-- The `p`-norm scales homogeneously. -/
private theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
private theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)












end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
private theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
private theorem lpNorm_eq3 (p : ℝ) (x : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : lpNorm p x = (|x i| ^ p + |x j| ^ p + |x k| ^ p) ^ (1/p) := by
  unfold lpNorm
  rw [sum3 (fun l ↦ ‖x l‖ ^ p) hij hik hjk]
  simp [Real.norm_eq_abs]
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

private theorem norm_support {ι : Type*} [Fintype ι] {p q : ℝ}
    (hpq : p.HolderConjugate q) (w x : ι → ℝ)
    (hw : (∑ i, |w i| ^ q) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have h := Real.inner_le_Lp_mul_Lq Finset.univ w x hpq.symm
  have hq : 0 ≤ 1/q := hpq.symm.one_div_nonneg
  have hr := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg (w i)) q) hw hq
  rw [Real.one_rpow] at hr
  have hn := lpNorm_nonneg p x
  have hm := mul_le_mul_of_nonneg_right hr hn
  simpa only [lpNorm, Real.norm_eq_abs, one_mul] using h.trans hm



private theorem power_ratio_upper {x y : ℝ} (m n : ℕ) (hn : 0 < n)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^m ≤ y^n) :
    x^((m : ℝ)/(n : ℝ)) ≤ y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr := Real.rpow_le_rpow (pow_nonneg hx m) h (one_div_nonneg.mpr hn0.le)
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast y n,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy,
    mul_one_div_cancel hn0.ne', Real.rpow_one] at hr
  simpa only [div_eq_mul_inv, one_div, one_mul] using hr

private theorem norm_support_interval {p b : ℝ} (hp : 1 < p) (hb : 1 < b)
    (hpb : p ≤ b) (w x : Fin 3 → ℝ)
    (hw1 : ∀ i, |w i| ≤ 1)
    (hw : (∑ i, |w i|^(b/(b-1))) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  have hqp : b/(b-1) ≤ p/(p-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have hq0 : 0 ≤ b/(b-1) := div_nonneg (by linarith) (by linarith)
  apply norm_support (q := p/(p-1))
    ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
  apply le_trans _ hw
  exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
    (abs_nonneg _) (hw1 i) hq0 hqp

private theorem norm_support_interval_cert {p b : ℝ} (m n : ℕ) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b/(b-1) = (m : ℝ)/(n : ℝ))
    (w v x : Fin 3 → ℝ) (hw1 : ∀ i, |w i| ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hpowers : ∀ i, |w i|^m ≤ (v i)^n) (hs : (∑ i, v i) ≤ 1) :
    (∑ i, w i*x i) ≤ lpNorm p x := by
  apply norm_support_interval hp hb hpb w x hw1
  rw [hconj]
  exact (Finset.sum_le_sum fun i _ =>
    power_ratio_upper m n hn (abs_nonneg _) (hv i) (hpowers i)).trans hs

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

private theorem raw_linear_data_bounds {k A T : ℝ} {X : Fin 3 → Fin 3 → ℝ} {N P : Fin 3 → ℝ}
    (h : RawLinearData k A X N P T) (hA : A ≤ 3) :
    (∀ j i, -3 ≤ X j i ∧ X j i ≤ 3) ∧
    (∀ j, -3 ≤ N j ∧ N j ≤ 3) ∧ (∀ i, -3 ≤ P i ∧ P i ≤ 3) ∧ (-3 ≤ T ∧ T ≤ 3) := by
  have hN (j : Fin 3) : 0 ≤ N j ∧ N j ≤ 3 := by
    refine ⟨h.Nnonneg j,?_⟩
    exact ((h.Ntotal j).trans h.Tcap).trans hA
  refine ⟨?_,?_,?_,?_⟩
  · intro j i;have hc := h.coord j i;have hn := hN j;constructor <;> linarith
  · intro j;have hn := hN j;constructor <;> linarith
  · intro i;have hn := hN i;have ht := h.Ptriangle i
    have hz := h.Pnonneg i;constructor <;> linarith
  · constructor <;> linarith only [h.Tone,h.Tcap,hA]



private theorem abs_signValue (b : Bool) : |signValue b|=1 := by
  cases b <;> norm_num [signValue]

private theorem abs_signedPair (X : Fin 3 → Fin 3 → ℝ) (signs : Fin 3 → Fin 3 → Bool) (i h : Fin 3) :
    |signedPair X signs i h|=|pair X i h| := by
  simp [signedPair,abs_mul,abs_signValue]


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
private theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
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


private theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

private theorem signed_chart_pair_norm {p k A d : ℝ} {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (h : OrderedChart p k A d X orders signs) (j : Fin 3) :
    lpNorm p ![signedPair X signs j (orders j 0),signedPair X signs j (orders j 1),
      signedPair X signs j (orders j 2)] = lpNorm p (pair X j) := by
  let A0 := signedPair X signs j (orders j 0)
  let A1 := signedPair X signs j (orders j 1)
  let A2 := signedPair X signs j (orders j 2)
  change lpNorm p ![A0,A1,A2] = _
  have h01 : orders j 0 ≠ orders j 1 := fun e => (by decide : (0:Fin 3) ≠ 1) ((h.permutation j).1 e)
  have h02 : orders j 0 ≠ orders j 2 := fun e => (by decide : (0:Fin 3) ≠ 2) ((h.permutation j).1 e)
  have h12 : orders j 1 ≠ orders j 2 := fun e => (by decide : (1:Fin 3) ≠ 2) ((h.permutation j).1 e)
  rw [lpNorm_eq3 p (pair X j) h01 h02 h12]
  simp [lpNorm,Fin.sum_univ_three,Real.norm_eq_abs,A0,A1,A2,abs_signedPair]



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

@[simp] private theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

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

@[simp] private theorem dot_totalNorm (p : ℝ) (X : Matrix3) :
    dotForm totalNormForm (chartPoint p X)=lpNorm p (total X) := by
  rw [totalNormForm,dot_unit]; rfl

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




private theorem chartPoint_bounded {p k A : ℝ} (hp : 1≤p) {X : Matrix3} (hX : RawFrame p k A X)
    (hA : A≤3) (i : Fin 16) : |chartPoint p X i|≤(3:ℝ) := by
  have H := raw_linear_data_bounds (raw_linear_data hp X hX) hA
  apply abs_le.mpr
  fin_cases i
  · exact H.1 0 0
  · exact H.1 0 1
  · exact H.1 0 2
  · exact H.1 1 0
  · exact H.1 1 1
  · exact H.1 1 2
  · exact H.1 2 0
  · exact H.1 2 1
  · exact H.1 2 2
  · exact H.2.1 0
  · exact H.2.1 1
  · exact H.2.1 2
  · exact H.2.2.1 0
  · exact H.2.2.1 1
  · exact H.2.2.1 2
  · exact H.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private theorem cyclicOther_distinct (i : Fin 3) (b : Bool) :
    i≠cyclicOther i b ∧ i≠cyclicOther i (!b) ∧ cyclicOther i b≠cyclicOther i (!b) := by
  revert i b
  decide




private theorem BaseRule.sound {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : ChartFacts θ p X o s) (r : BaseRule) : (r.row θ o s).eval (chartPoint p X)≤(r.row θ o s).bound := by
  have f := raw_linear_data h.pOne X h.chart.raw
  have hA : (θ.A:ℝ)≤3 := by exact_mod_cast h.ALimit
  have hAbs := chartPoint_bounded h.pOne h.chart.raw hA
  cases r <;> simp only [BaseRule.row,asRow_eval,asRow_bound,dot_unit,dot_add,dot_sub,dot_neg,
    dot_mul_const,dot_row,dot_pairNorm,dot_totalNorm,dot_coord,dot_total,dot_signedPair,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_neg,Rat.cast_zero]
  · exact f.Tcap
  · linarith only [f.Tone]
  · rename_i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_unit]
    · exact (neg_le_abs _).trans (hAbs j)
    · exact (le_abs_self _).trans (hAbs j)
  · rename_i i; linarith only [f.Ntotal i]
  · rename_i i; linarith only [f.Ptriangle i]
  · rename_i i; linarith only [f.Ptotal i]
  · rename_i i; linarith only [f.Tpair i]
  · rename_i i b
    obtain ⟨h₁,h₂,h₃⟩ := cyclicOther_distinct i b
    linarith only [f.reverse _ _ _ h₁ h₂ h₃]
  · rename_i i; linarith only [f.Pnonneg i]
  · rename_i i; linarith only [f.Nnonneg i]
  · rename_i i j b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_coord]
    · linarith only [(f.coord i j).1]
    · linarith only [(f.coord i j).2]
  · rename_i j b
    have H : -lpNorm p (total X)≤total X j ∧ total X j≤lpNorm p (total X) := by
      simpa only [total_eq,Pi.add_apply] using f.column j
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,dot_total]
    · linarith only [H.1]
    · linarith only [H.2]
  · rename_i i; linarith only [(h.chart.ordered i).1]
  · rename_i i; linarith only [(h.chart.ordered i).2.1]
  · rename_i i; linarith only [(h.chart.ordered i).2.2]
  · rename_i i
    have N : |signedPair X s i (o i 0)|≤lpNorm p (pair X i) := by
      rw [abs_signedPair]
      simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm h.pOne (pair X i) (o i 0)
    exact sub_nonpos.mpr ((le_abs_self _).trans N)
  · rename_i i; exact sub_nonpos.mpr (h.chart.main i)
  · rename_i i; linarith only [h.fullCap i]
  · rename_i b
    cases b <;> simp only [signedForm,if_false,if_true,Bool.false_eq_true,dot_neg,sumRowForm,
      dot_add,dot_row,Rat.cast_ofNat,Rat.cast_neg]
    · linarith only [f.sum]
    · linarith only [f.sum]


private theorem objectiveRow_absurd {θ : ChartParameters} {p : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} (h : ChartFacts θ p X o s)
    (L : ℚ) (hl : L<6*θ.k-3)
    (goal : (objectiveRow θ.k L).eval (chartPoint p X)≤(objectiveRow θ.k L).bound) : False := by
  have hL : (L:ℝ)<6*(θ.k:ℝ)-3 := by exact_mod_cast hl
  have f := (raw_linear_data h.pOne X h.chart.raw).failure
  simp only [objectiveRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_add,dot_pairNorm,dot_totalNorm] at goal
  linarith only [goal,f,hL]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false








private theorem RatioRanges.covers_bisection (R : RatioRanges) {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (h : R.Contains X o s) (i : Fin 3) (small : Bool) :
    (R.bisect i small false).Contains X o s ∨ (R.bisect i small true).Contains X o s := by
  rcases h i with ⟨h₀,h₁,h₂,h₃⟩
  cases small
  · by_cases H : signedPair X s i (o i 1)≤↑(((R i).loM+(R i).hiM)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro H (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro (lt_of_not_ge H).le (And.intro h₁ (And.intro h₂ h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
  · by_cases H : signedPair X s i (o i 2)≤↑(((R i).loS+(R i).hiS)/2)*signedPair X s i (o i 0)
    · left; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using And.intro h₀ (And.intro h₁ (And.intro h₂ H))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k
    · right; intro k
      by_cases e : k=i
      · subst k; simpa [RatioRanges.bisect,RatioBounds.cut] using
          And.intro h₀ (And.intro h₁ (And.intro (lt_of_not_ge H).le h₃))
      · simpa [RatioRanges.bisect,Function.update_of_ne e] using h k



private theorem ratioRow_sound {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool} {R : RatioRanges}
    {X : Matrix3} (hj : R.Contains X o s) (p : ℝ) (i : Fin 3) (small upper : Bool) :
    (ratioRow o s R i small upper).eval (chartPoint p X)≤(ratioRow o s R i small upper).bound := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hj i
  cases small <;> cases upper <;> simp only [ratioRow,Bool.false_eq_true,if_false,if_true,asRow_eval,
    asRow_bound,dot_sub,dot_mul_const,dot_signedPair,Rat.cast_zero] <;> linarith only [h₀,h₁,h₂,h₃]


private theorem capRow_sound (cap : AffineCap) {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {X : Matrix3} {p : ℝ} (i : Fin 3) (bound : lpNorm p (pair X i) ≤
      (cap.constant:ℝ)*signedPair X s i (o i 0)+(cap.middle:ℝ)*signedPair X s i (o i 1)+
        (cap.small:ℝ)*signedPair X s i (o i 2)) :
    (capRow cap o s i).eval (chartPoint p X)≤(capRow cap o s i).bound := by
  simp only [capRow,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_signedPair,Rat.cast_zero]
  linarith only [bound]




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem affine_norm_segment {a l u x α β γ δ c b b' : ℝ} (ha : 1≤a)
    (hL : l≤x) (hU : x≤u)
    (hl : lpNorm a ![1,α*l+β,γ*l+δ]≤c+b*(α*l+β)+b'*(γ*l+δ))
    (hu : lpNorm a ![1,α*u+β,γ*u+δ]≤c+b*(α*u+β)+b'*(γ*u+δ)) :
    lpNorm a ![1,α*x+β,γ*x+δ]≤c+b*(α*x+β)+b'*(γ*x+δ) := by
  rcases eq_or_lt_of_le (hL.trans hU) with h | h
  · have hx : x=l := le_antisymm (by simpa only [←h] using hU) hL
    simpa only [hx] using hl
  let t := (x-l)/(u-l)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr h.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr h)).mpr (sub_le_sub_right hU _)
  have hx : (1-t)*l+t*u=x := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr h.ne']
    ring
  have eqV : (1-t) • ![1,α*l+β,γ*l+δ]+t • ![1,α*u+β,γ*u+δ]=
      ![1,α*x+β,γ*x+δ] := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply,Pi.add_apply,smul_eq_mul] <;>
      first | (rw [←hx]; ring) | ring
  have H := (convexOn_lpNorm (ι := Fin 3) (E := ℝ) ha).2 (Set.mem_univ ![1,α*l+β,γ*l+δ])
    (Set.mem_univ ![1,α*u+β,γ*u+δ]) (sub_nonneg.mpr ht₁) ht₀ (by ring : 1-t+t=1)
  rw [eqV] at H
  calc
    _ ≤ _ := H
    _ ≤ (1-t)*(c+b*(α*l+β)+b'*(γ*l+δ))+t*(c+b*(α*u+β)+b'*(γ*u+δ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht₁)) (mul_le_mul_of_nonneg_left hu ht₀)
    _ = _ := by rw [←hx]; ring


/-- A norm cap on a rectangle intersected with the ordered half-plane `y ≤ x`. -/
private theorem lpNorm_affine_clipped_rectangle {p a l u l' u' c b b' x y : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    (hxL : l≤x) (hxU : x≤u) (hyL : l'≤y) (hyU : y≤u') (ho : y≤x) :
    lpNorm p ![1,x,y]≤c+b*x+b'*y := by
  apply (lpNorm_antitone_exponent_three ha hap _).trans
  have hx : max l l'≤x := max_le hxL (hyL.trans ho)
  have lower : BelowPairCap a c b b' x l' := by
    simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
      affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=l') ha hx hxU
        (by simpa [BelowPairCap] using hLower.1) (by simpa [BelowPairCap] using hLower.2)
  have upper : BelowPairCap a c b b' x (min x u') := by
    rcases le_total x u' with h | h
    · rw [min_eq_left h]
      have hx' := le_min hxU h
      have H := hDiagonal (hx.trans hx')
      simpa only [BelowPairCap,one_mul,add_zero] using
        affine_norm_segment (α:=1) (β:=0) (γ:=1) (δ:=0) ha hx hx'
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
    · rw [min_eq_right h]
      have hx' := max_le hxL h
      have H := hUpper (hx'.trans hxU)
      simpa only [BelowPairCap,one_mul,add_zero,zero_mul,zero_add] using
        affine_norm_segment (α:=1) (β:=0) (γ:=0) (δ:=u') ha hx' hxU
          (by simpa [BelowPairCap] using H.1) (by simpa [BelowPairCap] using H.2)
  simpa only [one_mul,add_zero,zero_mul,zero_add] using
    affine_norm_segment (α:=0) (β:=x) (γ:=1) (δ:=0) ha hyL (le_min ho hyU)
      (by simpa [BelowPairCap] using lower) (by simpa [BelowPairCap] using upper)

/-- The clipped-box cap rescales from pair-coordinate ratios to a physical chart row. -/
private theorem chart_clipped_rectangle_cap {p k A d a l u l' u' c b b' : ℝ}
    (ha : 1≤a) (hap : a≤p)
    (hLower : BelowPairCap a c b b' (max l l') l' ∧ BelowPairCap a c b b' u l')
    (hDiagonal : max l l'≤min u u' →
      BelowPairCap a c b b' (max l l') (max l l') ∧ BelowPairCap a c b b' (min u u') (min u u'))
    (hUpper : max l u'≤u → BelowPairCap a c b b' (max l u') u' ∧ BelowPairCap a c b b' u u')
    {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (hx : OrderedChart p k A d X o s) (i : Fin 3) (hm : 0<signedPair X s i (o i 0))
    (hZ : l*signedPair X s i (o i 0)≤signedPair X s i (o i 1))
    (hZZ : signedPair X s i (o i 1)≤u*signedPair X s i (o i 0))
    (hW : l'*signedPair X s i (o i 0)≤signedPair X s i (o i 2))
    (hWW : signedPair X s i (o i 2)≤u'*signedPair X s i (o i 0)) :
    lpNorm p (pair X i)≤c*signedPair X s i (o i 0)+b*signedPair X s i (o i 1)+
      b'*signedPair X s i (o i 2) := by
  let M := signedPair X s i (o i 0)
  let U := signedPair X s i (o i 1)
  let V := signedPair X s i (o i 2)
  have hM : 0<M := hm
  have ho : V/M≤U/M := div_le_div_of_nonneg_right (hx.ordered i).2.1 hM.le
  have h := lpNorm_affine_clipped_rectangle ha hap hLower hDiagonal hUpper
    ((le_div_iff₀ hM).mpr hZ) ((div_le_iff₀ hM).mpr hZZ)
    ((le_div_iff₀ hM).mpr hW) ((div_le_iff₀ hM).mpr hWW) ho
  have hs : M • ![1,U/M,V/M] = ![M,U,V] := by
    ext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, hM.ne']
  change lpNorm p (pair X i)≤c*M+b*U+b'*V
  rw [← signed_chart_pair_norm hx i]
  change lpNorm p ![M,U,V]≤c*M+b*U+b'*V
  rw [← hs,lpNorm_smul (by linarith only [ha,hap] : 0<p),abs_of_pos hM]
  calc
    _ ≤ M*(c+b*(U/M)+b'*(V/M)) := mul_le_mul_of_nonneg_left h hM.le
    _ = _ := by field_simp [hM.ne'] <;> ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false



private theorem upperPowerCheck_sound {x a y : ℚ} (H : upperPowerCheck x a y) (ha : 0<a) :
    (x:ℝ)^(a:ℝ)≤(y:ℝ) := by
  by_cases hx : x=0
  · subst x
    have hA : (0:ℝ)<a := by exact_mod_cast ha
    have h : 0≤y := by simpa only [upperPowerCheck,if_true] using H
    rw [Rat.cast_zero,Real.zero_rpow hA.ne']
    exact_mod_cast h
  · unfold upperPowerCheck at H
    rw [if_neg hx] at H
    exact rational_rpow_upper (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2



private theorem lowerPowerCheck_sound {x a y : ℚ} (H : lowerPowerCheck x a y) (ha : 0<a) :
    (y:ℝ)≤(x:ℝ)^(a:ℝ) :=
  rational_rpow_lower (logWitnessFor x) (logWitnessFor y) H.1 H.2.1 ha.le H.2.2




private theorem VertexPowerData.sound {c : VertexPowerData} {p x y r : ℚ} (H : c.Valid p x y r) :
    lpNorm (p:ℝ) ![1,(x:ℝ),(y:ℝ)]≤(r:ℝ) := by
  have hp : (0:ℝ)<p := by exact_mod_cast H.1
  have hx : (0:ℝ)≤x := by exact_mod_cast H.2.1
  have hy : (0:ℝ)≤y := by exact_mod_cast H.2.2.1
  have hr : (0:ℝ)<r := by exact_mod_cast H.2.2.2.1
  have hX := upperPowerCheck_sound H.2.2.2.2.1 H.1
  have hY := upperPowerCheck_sound H.2.2.2.2.2.1 H.1
  have hR := lowerPowerCheck_sound H.2.2.2.2.2.2 H.1
  have hS : (1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ)≤(r:ℝ)^(p:ℝ) := by
    push_cast at hR
    linarith only [hX,hY,hR]
  have hB := Real.rpow_le_rpow (by positivity : 0≤(1:ℝ)+(x:ℝ)^(p:ℝ)+(y:ℝ)^(p:ℝ))
    hS (one_div_nonneg.mpr hp.le)
  rw [one_div,Real.rpow_rpow_inv hr.le hp.ne'] at hB
  unfold lpNorm
  simp only [Fin.sum_univ_three,Real.norm_eq_abs]
  change (|(1:ℝ)|^(p:ℝ)+|(x:ℝ)|^(p:ℝ)+|(y:ℝ)|^(p:ℝ))^(1/(p:ℝ)) ≤ (r:ℝ)
  rw [abs_one,Real.one_rpow,abs_of_nonneg hx,abs_of_nonneg hy,one_div]
  exact hB






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5500000



private theorem ClippedCapPowers.at_vertex {v : VertexPowerData} {C : RectangleCap} {a x y : ℚ}
    (h : v.Valid a x y (C.value x y)) :
    BelowPairCap a C.affine.constant C.affine.middle C.affine.small x y := by
  have hv := VertexPowerData.sound h
  unfold RectangleCap.value at hv
  push_cast at hv
  exact hv

private theorem clipped_cap_row_sound {data : Fin 6 → VertexPowerData} {C : RectangleCap} {a : ℚ}
    {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    {R : RatioRanges} (hData : ClippedCapPowers.Valid data C a) (ha : (1:ℝ)≤a) (hap : (a:ℝ)≤p)
    (hX : OrderedChart p k A d X o s) (hR : R.Contains X o s) (i : Fin 3)
    (hDomain : R i=C.domain) (hm : 0<signedPair X s i (o i 0)) :
    (capRow C.affine o s i).eval (chartPoint p X)≤(capRow C.affine o s i).bound := by
  have qi := hR i
  rw [hDomain] at qi
  have hLower := And.intro (ClippedCapPowers.at_vertex hData.1) (ClippedCapPowers.at_vertex hData.2.1)
  have hDiag (h : max C.domain.loM C.domain.loS≤min C.domain.hiM C.domain.hiS) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.1 h).1) (ClippedCapPowers.at_vertex (hData.2.2.1 h).2)
  have hUpper (h : max C.domain.loM C.domain.hiS≤C.domain.hiM) :=
    And.intro (ClippedCapPowers.at_vertex (hData.2.2.2 h).1) (ClippedCapPowers.at_vertex (hData.2.2.2 h).2)
  exact capRow_sound C.affine i (chart_clipped_rectangle_cap ha hap
    (by simpa only [Rat.cast_max] using hLower)
    (fun h => by simpa only [Rat.cast_max,Rat.cast_min] using hDiag (by exact_mod_cast h))
    (fun h => by simpa only [Rat.cast_max] using hUpper (by exact_mod_cast h))
    hX i hm qi.1 qi.2.1 qi.2.2.1 qi.2.2.2)





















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

open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def clippedListBound {m : ℕ} (rows : Fin m → Row 16) (weights : Fin m → ℚ)
    (goal : Row 16) : ℚ :=
  (List.ofFn fun i => weights i * (rows i).bound).sum +
    3 * (List.ofFn fun j =>
      |goal.coefficient j - (List.ofFn fun i => weights i * (rows i).coefficient j).sum|).sum

private theorem clippedListBound_eq {m : ℕ} (rows : Fin m → Row 16)
    (weights : Fin m → ℚ) (goal : Row 16) :
    clippedListBound rows weights goal = certificateBound rows weights 3 goal := by
  simp only [clippedListBound, certificateBound, combined, List.sum_ofFn]

private def ClippedReplayLeaf.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) (leaf : ClippedReplayLeaf ns nc nb) : Bool :=
  (if leaf.objective then decide (3 - 6 * M.core.parameters.k < leaf.lower)
    else decide (0 < leaf.lower)) &&
  (List.finRange leaf.count).all (fun j =>
    decide ((leaf.rules j).Valid M R) && decide (0 ≤ leaf.multipliers j)) &&
  decide (clippedListBound (fun j => (leaf.rules j).row M R) leaf.multipliers (leaf.goal M)
    ≤ (leaf.goal M).bound)

private theorem ClippedReplayLeaf.valid_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (leaf : ClippedReplayLeaf ns nc nb)
    (h : leaf.checkList M R = true) : leaf.Valid M R := by
  simp only [ClippedReplayLeaf.checkList, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_⟩
  · by_cases ho : leaf.objective = true
    · simp only [ho, if_true] at h ⊢
      exact of_decide_eq_true h.1.1
    · simp only [ho, Bool.false_eq_true, if_false] at h ⊢
      exact of_decide_eq_true h.1.1
  · intro j
    have hj := List.all_eq_true.mp h.1.2 j (by simp)
    exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hj).1,
      of_decide_eq_true (Bool.and_eq_true_iff.mp hj).2⟩
  · rw [← clippedListBound_eq]
    exact of_decide_eq_true h.2

private def ClippedChartTree.checkList {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (R : RatioRanges) : ClippedChartTree ns nc nb → Bool
  | .split i s l r => l.checkList M (R.bisect i s false) && r.checkList M (R.bisect i s true)
  | .order i => decide ((R i).hiM < (R i).loS)
  | .leaf c => c.checkList M R

private theorem ClippedChartTree.check_of_checkList {n ns nc nb : ℕ}
    {M : ClippedChartReplay n ns nc nb} {R : RatioRanges} (tree : ClippedChartTree ns nc nb)
    (h : tree.checkList M R = true) : tree.check M R = true := by
  induction tree generalizing R with
  | split i s l r left right =>
    have checked := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨left checked.1, right checked.2⟩
  | order i => exact h
  | leaf c => exact decide_eq_true (c.valid_of_checkList h)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem abs_int_cast (c : ℤ) : |(c : ℝ)| = (c.natAbs : ℝ) := by
  by_cases h : 0 ≤ c
  · rw [abs_of_nonneg (by exact_mod_cast h)]
    simpa only [Int.cast_natCast] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_of_nonneg h).symm
  · have hn : 0 ≤ -c := by omega
    rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h), ← Int.natAbs_neg c]
    simpa only [Int.cast_natCast, Int.cast_neg] using
      congrArg (fun t : ℤ => (t : ℝ)) (Int.natAbs_of_nonneg hn).symm

private theorem integer_support_interval {p b : ℝ} {m n D : ℕ} (hD : 0 < D) (hn : 0 < n)
    (hp : 1 < p) (hb : 1 < b) (hpb : p ≤ b)
    (hconj : b / (b - 1) = (m : ℝ) / n) (c : Fin 3 → ℤ) (u : Fin 3 → ℕ)
    (hbox : ∀ i, (c i).natAbs ≤ D)
    (hpowers : ∀ i, (c i).natAbs ^ m * D ^ n ≤ (u i) ^ n * D ^ m)
    (hs : u 0 + u 1 + u 2 ≤ D) (x : Fin 3 → ℝ) :
    (∑ i, ((c i : ℝ) / D) * x i) ≤ lpNorm p x := by
  have d : 0 < (D : ℝ) := by exact_mod_cast hD
  have absEq (i : Fin 3) : |(c i : ℝ) / D| = ((c i).natAbs : ℝ) / D := by
    rw [abs_div, abs_int_cast, abs_of_nonneg d.le]
  apply HlawkaSchatten.DiagonalCutoff12.norm_support_interval_cert m n hn hp hb hpb hconj
    (fun i => (c i : ℝ) / D) (fun i => (u i : ℝ) / D) x
  · intro i
    rw [absEq]
    exact (div_le_one d).mpr (by exact_mod_cast hbox i)
  · intro i
    positivity
  · intro i
    rw [absEq, div_pow, div_pow]
    apply (div_le_div_iff₀ (pow_pos d _) (pow_pos d _)).mpr
    exact_mod_cast hpowers i
  · rw [← Finset.sum_div, Fin.sum_univ_three]
    exact (div_le_one d).mpr (by exact_mod_cast hs)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem lpSupportRow_of_norm_support {n : ℕ} {p : ℝ} (w : SupportCertificate n)
    (kind : Fin 4) (X : Matrix3)
    (hNorm : ∀ x : Fin 3 → ℝ, (∑ i, (w.weights i : ℝ) * x i) ≤ lpNorm p x) :
    (lpSupportRow w kind).eval (chartPoint p X) ≤ (lpSupportRow w kind).bound := by
  simp only [lpSupportRow, asRow_eval, asRow_bound]
  by_cases h : kind.val = 3
  · have H := hNorm (total X)
    simp only [h, if_true, dot_add, dot_sub, dot_mul_const, dot_total, dot_totalNorm, Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]
  · have H := hNorm (X (Fin.ofNat 3 kind.val))
    simp only [h, if_false, dot_add, dot_sub, dot_mul_const, dot_coord, dot_row, Rat.cast_zero]
    rw [Fin.sum_univ_three] at H
    linarith only [H]

structure ClippedRowsHold {n ns nc nb : ℕ} (M : ClippedChartReplay n ns nc nb)
    (p : ℝ) (a : ℚ) (X : Matrix3) : Prop where
  chart : ChartFacts M.core.parameters p X M.core.orders M.core.signs
  pLower : (1 : ℝ) ≤ a
  aLeP : (a : ℝ) ≤ p
  caps : ∀ j, ClippedCapPowers.Valid (M.capPower j) (M.caps j) a
  mainPos : ∀ i, 0 < signedPair X M.core.signs i (M.core.orders i 0)
  bank : ∀ j, (M.bank j).eval (chartPoint p X) ≤ (M.bank j).bound
  extra : M.core.extra.eval (chartPoint p X) ≤ M.core.extra.bound
  support : ∀ j, (lpSupportRow (M.core.support j).witness (M.core.support j).kind).eval (chartPoint p X)
    ≤ (lpSupportRow (M.core.support j).witness (M.core.support j).kind).bound

private theorem bound_eq {L U : RatioBounds}
    (h : L.loM = U.loM ∧ L.hiM = U.hiM ∧ L.loS = U.loS ∧ L.hiS = U.hiS) : L = U := by
  cases L
  cases U
  simpa only [RatioBounds.mk.injEq] using h

private theorem ClippedChartRule.sound_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (r : ClippedChartRule ns nc nb) (valid : r.Valid M R) :
    (r.row M R).eval (chartPoint p X) ≤ (r.row M R).bound := by
  cases r with
  | core r =>
    cases r with
    | base t => exact t.sound h.chart
    | ratio i s b => exact ratioRow_sound hR p i s b
    | cap _ j => exact Fin.elim0 j
    | extra => exact h.extra
    | support j => exact h.support j
  | bank j => exact h.bank j
  | cap i j =>
    exact clipped_cap_row_sound (h.caps j) h.pLower h.aLeP h.chart.chart hR i
      (bound_eq valid) (h.mainPos i)

private theorem ClippedReplayLeaf.sound_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (c : ClippedReplayLeaf ns nc nb) (hc : c.Valid M R) : False := by
  have hA : (M.core.parameters.A : ℝ) ≤ 3 := by exact_mod_cast h.chart.ALimit
  have H := HlawkaSchatten.LinearCertificate.sound (fun j => (c.rules j).row M R) c.multipliers 3 (c.goal M)
    (chartPoint p X) (fun j => (hc.2.1 j).2) (fun j => (c.rules j).sound_rows h hR (hc.2.1 j).1)
    (by norm_num; exact chartPoint_bounded h.chart.pOne h.chart.chart.raw hA) hc.2.2
  by_cases ho : c.objective = true
  · have hb : 3 - 6 * M.core.parameters.k < c.lower := by simpa only [ho, if_true] using hc.1
    exact objectiveRow_absurd h.chart (-c.lower) (by linarith only [hb])
      (by simpa only [ClippedReplayLeaf.goal, ho, if_true] using H)
  · have hb : 0 < c.lower := by simpa only [ho, Bool.false_eq_true, if_false] using hc.1
    have hB : (0 : ℝ) < c.lower := by exact_mod_cast hb
    simp only [ClippedReplayLeaf.goal, ho, Bool.false_eq_true, if_false,
      asRow_eval, dot_zero, asRow_bound, Rat.cast_neg] at H
    linarith only [H, hB]

private theorem ClippedChartTree.sound_of_rows {n ns nc nb : ℕ} {M : ClippedChartReplay n ns nc nb}
    {p : ℝ} {a : ℚ} {X : Matrix3} (h : ClippedRowsHold M p a X)
    {R : RatioRanges} (hR : R.Contains X M.core.orders M.core.signs)
    (tree : ClippedChartTree ns nc nb) (checking : tree.check M R = true) : False := by
  induction tree generalizing R with
  | split i s l r left right =>
    have both := Bool.and_eq_true_iff.mp checking
    rcases R.covers_bisection hR i s with a | b
    · exact left a both.1
    · exact right b both.2
  | order i =>
    have hr := of_decide_eq_true checking
    have hlt : ((R i).hiM : ℝ) < (R i).loS := by exact_mod_cast hr
    have hin := hR i
    have H := (hin.2.2.1.trans (h.chart.chart.ordered i).2.1).trans hin.2.1
    exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right hlt (h.mainPos i))
  | leaf c => exact c.sound_rows h hR (of_decide_eq_true checking)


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



end HlawkaSchatten.MiddlePrimal
end

section


open scoped BigOperators

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[854908907990806595881823906774465331925097491141863761042772660583878694901245500839684456013497089227444668304046864632626062219336818318730281416695872097386025959868154385675145183446458202484036393270941613508828654130268070808513678142562145337227865095401523126425508135420562490178403424005185074456658215334740657592966432710197731130948925205097631346805811156906062770864639884672476499351971907811848992,
  935400274466441500317549573212646058611246692809203491238761748594176621879681624523759661564540035037506103624810363472206908575322989289407641640499391163013221922410845425538310446799061237583043605719268438110013539301324297743958699236559560445150874718908532731039680057804478149682176687699619182160521372490289743478703305659612159905926049894215765618549259397768735860323237827657633141958530696613194670,
  966433231355113849629259550388256166891666255134194059302008624138901093162887835095647045187852093887883105065865301354772434667236905303800079347694354281789268017334526285986111678091091491490823068995768410533282067207386013130041556230200864130430046730855187560280364803890590264004244992040359502188105346378749557636545551496343220304926263784873905768034222440153229796528660527560089568223218861709758496,
  983270839375900429615459703534738165898913521459433777301832832219145995749101514558033038085175533636439299667942434499398279593164991407189066412720789656983866142748990297803216515502960678747716776307430526571927291362212627955548524449900801820606856866576665546498758786540272779622337681587038982597827386339731679511386554514329954640255457903968238261846509040240973224200494559863478666999525053880479934,
  947444169233741778022627779247666047968307163585590181034257417101823770726706226322879764357020885102220888037359344465965705645472369590723483469010733397592218163155362973771236087202048276371457020526047088826516143275551746455380096944896281537977301331330801660885018754335515693821271614038513112192965637587191201936519285336890206009387860444985275929601479212892195277316555755629999550782653091850351572,
  882922936637379349875953138875531723867736902066834791887798059833707998403015982209174357375132483648150076144251851308714705516215606866254057137547816041889640885722788137215235176262863116163648432153254193290444675924034229029382272686558246896000359593808298046693922562588486133583150212402329468437791731031387834867172821212893222745469231274929623754798736569169945143096795197648659347764617802407129898,
  963167484006054701692030283272866391079481311487048554075041979980944360718575491865291135709590674513450738035178391559314550596213055085846575630919078997551804456144532035843827567606827345688211353855643714730373691223954857583811654086389580097802284499842425485863649883569600350627084941819092820299135982907402572446743049857355429523242428993816067482495426010571111890473420181403502346827627034408419001,
  950133059217967049912726799312476599102465801655655109600194798957713126219321848159294002365225308023639107758304650201326316232437935316791859448911875675858286163609000507786450761009576612975169705581931313867049409914676066000619771206557388037673049768479811725761173326041989175453353655127351630095727100167661128677631901483416721994328551604877453160380656962837540173006330240839131289184519408315919273,
  751136209093495082650415184704969817031048533906647367138428808801304388893661314300817596677322234132919772633906787701809433482246176825876743135447567635306522791367923059494523176813921283996277902525141967429332250754353951551865712898115095806978402512948921632350569721909166064556295182833896664465615203069515499973783670937458453215402516756254127199613352356117645577807037869080599162299055360070040561,
  897040636952103363986081927458780314530422404354742378241524933545705812209970329530827150153126121241869082348041874478142334091851208747201039660907664950428873033550022470882868131044017907730820581003594691850534439346315121836286545272513426356287084278904915614145837060936908765477350416939727501839797932046816512843147150711696669312176381107339814491083018130021341870375343105574473015666992281845701872,
  495673454297654826533143054286914512479017169304824281697640340799091545310316711424296462420320189302464287302583963945319388300836137787918121736203300893103627916584380966174852569913175052540877115568971618697871013772543383479827936470281514438019859361399615892521738463662475931592902783638910696168457449580907331424406492208443635327686466929891148598228683598679141692903689916814270484433534112872046269,
  975880856609579295867020794681081032375618025181923338920096545009867282982003204858871373186202401835646398897500468776275226119329718611047599772194453942400818263844931655763383163204843404944339807943774594927072876391877222094709783821384110352125362794259475466268780678379479011869123447051156258592200363519843703952200834010579145373264399251141865533100523836766191901649656253386646747088372933113527651,
  787123920159364084634809556283198296572238179087865577061995615850243311009683621657832234407729266236750430111500509099883250835947471302565150454892023943651186516513542792990444847096085127575445325541291346896580516983552809567237574940194737432629338459129022451111320411426141179796626746440692058163086285609348507977546950318338042816648045944418853023697681795370277265271940732406566249642252632939413875,
  1034024750667649285199397508116044914831188195235328300269024948138984866975439669945813072594703149634656003627054662673678611490912534182561617985288560048234588910746659645563267643937717726221230433401924765509093842739998149337626897618958839609671242170193923209801018817603081939991710502543575992889884350725649971585658859324847586518757074061515383039545538350664233808313112292836496295384459733516251568,
  901494475617143474173620547522327659465886548892694428653403040387446150446888777593765358341989829068677382240586054667698648768631079331309729147876815480625231601282942895444537332432010591757754882825056350917237087582819722678650255313706264553672914552499426533243128301236006653345385766272810111270950880647040642462803313596071361745110530924620069021120404785671840512396691883933417833103831552042541967,
  560195504155447955727209256280357476104445067110633328688757865182839611888379412938153086222164844601243835435602864287857317723824207547192677903340503573627668159125857302674545104668361067551154372278010297489372422597304851053531987609224325987785033466892422306266024489219669511232807259661051448420164050101113174883239471359640850903996766903484516592565301180685952379283975175202747750908841147983691534,
  1087574686858950071391080615279144280226980046696784262679361315217232387075215653944257473852781906159477836804830420544714157210541150180504835278588863972485259763087705595113153234662797387286631917084782178284237490554270644584164248370389954813239114490342348316762393389472972263029572899352545453468729971180820708744469311583908398477596388797880894870739464446123947526093557226321164311383662356671048298,
  574162718641271285494888758045751150456127888606433200296335808619452657497107011013048454598650355706931359157485778907796708927719308737991266516695097753081702741710961101630181660402793885502290477057536773266677808274711816800240043473018741381173266254348266610511830348157487322633390236221859235810080317894206812362046544137761864008972812637025425986005425124644712329457065174541951348289599841182725158,
  965512927167682623659903564711121519906869235128096120706427212402023143374789433754130546993542611193032893360212264813299028575519332165904163583210152107419402468347338398729501636642435944441873900992627561654957002331096076112968837300472441702641655507565001384687720852776712542936239117886416365738007137047752513547096636084774670983545819303978052878799783350564580829844987113018154510427052974952913315,
  1010733533717917450462369273319528491695501885698960442371540171781808760494655781911269806954173381652216779213780132538115777362723013811422644068022473136807837369315400279989502039230317837701946008239705070086982018974388945897474926640525094133731429492304884482553993404463566730136854746405500812631296504508865721272203405083567250108890800227223227340983402143743670738745213530190462290999853804883331277,
  774547487574549361883579716073507821447814506332906730775954436233620464123420339064747807231263957096099298405523835619314453772434143125710276629037124336999149121114424915898628028124652376108517070726871277425843468140478011626256834153601217767690022573450198871435832062472205085811049980485547088370084240748726061487846145752743863688733156983705960288201412539012000727992630623345672481182740003766123963,
  872524919763378335735934441720939636302424827703404382135114842593365863757005061165846346942361302244077072685808069903914506917221353483959062202236828377805752909537306050236358810206344268575137984829094036707802214768491745281598330614619504460196881238677474052008963178381851287969746525128320199415092679376359109114921259595374952400186622797216287051183508460208737722861917952546866582788400734124328089,
  719139175105889627153696012128967278812020795666978309240072044890998896449675516630975644025909305642150376456932260814223127802988628911224288175882745144398291704517867236470945043800704761364030914244693385892514063767221280606590108354747083688323819736270298784902341956144802225389035401233794379329685173337348958008496317054321718365716956936911551509190824467374298524178897253154307524723819119027425672,
  1160801409839830663055602203602614739892302648235042436611289653844856241806171242708710186847398283954731019528191423398228264625534608190392609270912357077373610724491852093390507776226680377893431946829419663495928543345049500430769530653235065416793218450548292364556227858347901526262482820456232589695566595671796858667481757591711909333974376002758607902921961330050828310966657779609838560492527433002591737,
  1181745919693678462802512157770278934203249294281590277860274584194568844411628474681740333462227311689937143753290943387661810268768245690680444305093917655266849040417400563507805123456424435683245693240922493821304966286409842730423464997267263505433923898374595439578660347454377018161624233969485924357635379258316175286196748105397798613588847711291428824581563455132939290140903837101548514524547923708604467,
  608358898656393846774492384425659756333014567127563457767821033833056893269434846403393436276524791529332876887742706240884272898436664594495356438492483312693986874831199646231888351996019393621461982821025406242435676136291096039376818976281007692355545733395653153574614204799118961828431377375485206319709438087843059667210591042502333504257018864661371011186347012878696355672460495500535467897592281718365364,
  1061020839295393927964160379430693219958307069576016334818372408041046839929397916240705159494190886178101595954670370783175585016533718736074328366566931073392259497456254389781367045659718266792568606126122685821203818012231004533409591552890947545247309218914299988006691687310350574170132053510570352074442892335967988725123043464790002396396630824607045965273453991539830320863493338381736208599424207988030157,
  1156024391821115510586973698737694113014922767694739797675033627130191903597506668550369503929237731297963603326962053835372604810808474035787463282976338076121066635293511730381382838259857491711013022672762024459563015372346306221636487796563987860835370286299351179952113388224220601667734880497111539478396013812203242055516588589793220367002861217312458421349621444248953100516656426857196263452197366485465204,
  1077059330367926516403345422050546585496449155015521479990969829529157895774392371008212346890383443305603501513430070956916379988609445350221869238106855064576662814716481788223155366040727331371209622473736411386779707163483314520127968160772848104378495030639106351913635631607334608287037586176717264037240750753236977673871321326324797340833581068389461338058815085969603830337444640284561635623155173601753512,
  637698946867993482622961769378706054175505062446850438458520359421736717061196133279071212100426284775900735576054970972302404010345124539175375991693400489425237959259519821154476491992998389050105819136024190717512648906183763429923856292293657775425258647451657832076186258380111510253990485379397853774252892913105234085317329703328217425858806515381645932203982630615900832370371328049716657911665050913478911,
  799853211431331976454980030255772058057579714726944933834456674387673370212386082635179433077179186083125702277523036387070607830843454422252209077965271017880534238062126160111359991486583957292318130980588646709995636357380327075116147733761589575889795962062392667888966167344278832987899712294001825052186584527824742248385140194598361770502222863709886825478820192147031445250371669276425969597274074838170488,
  809937711696668651432148284503226657842958294469244518713921588879695579800156014903303500533984257514296944164644237340461336393162315719267387974684321184809170934479381663071681169457759295632811585685987426535310060752885129223999269758641373516870766307807729205645173110846954545000966702884665869881401656338563391422738612354616945823480875109476064130894264030321844097860623046520378922505074585363880641,
  613579354931661131003400072311825254878574608385875098773372540492212726307111299491892825409421857363365648973087534916609391149840110485484239513463710483818389178587170454349858179589462900453909788468637746865322289451003986773476256493666041154429313606045293112170852953956808826852502961267807820739553345154160703217242297368159454600432411571029858767567712776726305652987054766772558238380347292125927219,
  814658692881233646245249600697178148129265101225262554372607792093169301935904274503526948117582767256670846841483595449745948462024868891815271175375706014558351466742836626384313767176311533662666124440928175229334375098330262080136463992552441413417721146831879469563156408792459623371607936408153021804493557841260418695889350843517601871320336683326893488714562442556203298498935629858256710848777542700360284,
  825834498199652257242266040446971870550656821297759290995151848985178040760503220014292578634672772641878899669450506712471496837161307784557598528756347824616702749057412905982732522548332107298865841130027368109777840570711117845008403233512339107517821001993115016486462365769022602107482128205463767189574331406145572932459075949061966158839334359889986891693123036128368805400871678575230758276197234512790472,
  1196742976032002235218065154579589293600949512417111762667485080775869365141592518228777499307160274648616055220711660280206147390390906094312034594617180660218934991289914147668207268839405813443212493606085087786681613299786159683978630977530688091114064682622819912841916324759368973398928279974932199980008249303289818964678252945402462761520762740612333066163400111984292925648407279113151354202729138011902393,
  803145172323761630286578648081314143282008777496447836579935287261056484914218850577372935739288978805869430352168388476505745552607681261912828505438869464159016303447807069650426508106481053246581697212322427577239968650417132810310369707112214655364499835384062456617255102630699790460494390511604178856024833656899662805742658242006603919700581301805088534556047171330032220397825421526976615006960278707755603,
  682819442446462634427277736502207211172838434576685842414228946806516382556996489099127200445868869753400768045907939695225345745292545927589987022587010274308665486296445922857818802417795129656656763932581826247572039672710798302278757287355956201803748246740972958269139449615041315644557054721008563750374686784767507357266589859306230831827554951679317116970259547495500867494394494934149093565922002621765732,
  1073087924917690607922809609745518158074661357615113260516032930060472426719207341239508316056942317870087382858441466090349459104542085466932072101524356552300599579722539408829099427465029312575186481991220137851075695393571532913038492677635317042156398758488959366613884441838343536433365000029925476526273815153021923388188950173353976079767508052028304001218582520256410392137109065888123089508644511946924562,
  899452923077691589338498459578469618228666369363452710857113157375641609759919971857466550091560027562984160832111131196329691063609427084079832633478665750346804349070772032987150326321448312820177858429478068728249343780549770041795188553113717249166939244636579884873080807330778849365655274775464527147409100133720149439443982645490030719709175526488005492510136326307681274511193640032975174699792711149085439,
  614805200246502086604671440479800852435438627658650572121886636095541046664913279382130604480102505958594410700657211393705516435961667332736744668075846742500837628448231404456139339461422520279962411885095658159598139483393993834370908081003803730685591056112183589465877673870529326045652233503700529161202856213726452806730565864912488155086253044453314180604313531673549358025778684187129430682024050082982986,
  1303685279834643280817254743964279528075678921208416891732641956633051095250090497595351985623816367416946856654605858494682883705098016718960294409887370800905343472267874825424889038373155889322101413312637985236845869782255682169518172976109753671917834878140907692877108686593150690193781664496408320106211784268663318629319465218035]

private def model : ClippedChartReplay 128 669 48 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10083349205517/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(154454106343/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(154454106343/1250000000000:ℚ),(-22555900717/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(181477770323/312500000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(45851391617/100000000000:ℚ),(135104415693/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 669 48 4 :=
  .split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3312352163067514507158043815103597863483939059517161809299696495407020797723965688177944371092107612851376203357491782522711579673200187309173938261396009082579768674841666181979770858315634512218353433973028577175128033273368106980973624611590400 (-11826681617553864045597/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312390634385159996266594563417595442620533376132871306918330037674867088565930520466050394737436332417181149254589562840673648111659014137845299353270505159327562365918818837249885324876843234016840007120884745429790130621412167514346278183522564 (-59134093938065188847829/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313431678138493283516955134540612826376265433733305452472388168994090734017800722160018190762164108407892209108460978817435683040618168896524460057711294672084548873128918609660380877065160083826071251446478187541296411949801389021343681614467331 (-3697042502290856645133/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3304815301144643839592155025181422392672067188670829539733523636263431195615021225717839885627523827660009865430234962822011819051595032413669510149926565858714098275825244249739890067493763276745038811788562152587346675418476003746944904716001410 (-58998856220946320436177/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3312350287688455019052100901257159041479307740617057642435300297462034865364603247854311872045218833365002035014771865972585143850142606180795975359060842207834368057158997289118188116476166810622221891367119609357079678389074112367915767421227264 (-1478334321227674415979/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312264853753533366023225424389526650300827908771689030718205086896434192103358263464137468090496821957390211158419055512904389039088340473192336504075912175361710054931723586776714851145456779231990881222842238828516785175410261575722733832524036 (-118263697473323370807/31000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311778010559139227211103610238357966904758493956430967232513420693936702032199204163186445570079111989991291243814950418951930912892311866911006336555323535533401081749728932234224045281228134574906381993758106611351091203759014823519027645141251 (-5912315846166413554479/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299408270753656551723911525497942584016381372595050934267840280171325850880381824827029499873289545167231995704478673329493177918980005073028185716453079311861571405867266635240986143510110165862810176832616699198900865005872490629881449013334146 (-1178046559283719120977/310000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3303596539178515303465517048276620971937563283351752390098318945240272874169586291919284483355189476745781103459938309407478141285913222061071091864007789036797075619009965406803515177178779229819410403808959358756893333944758270594068382684303624 (-29488549272461478912123/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303596539178515303465517048276620971937563283351752390098318945240272874169586291919284483355189476745781103459938309407478141285913222061071091864007789036671129040472846596544157696516128423907547152598761172352184686370066059342693563648987400 (-58977098598161488918581/15500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3299628028713696463038883669917543872542856043233696677167923323955260203825861220403910301304141887963969458860519476227476918468068859812575698362799381453327975994116043184734799834891773612856819433192735580868858744115615504808586852922110080 (-3681640708123338625599/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299628028713696463038883669917543872542856043233696677167923323955260203825861220403910301304141887963969458860519476227476918468068859812575698362799381453327975994116043344892122418305640424538746470582016143015162628702193702563009773254029440 (-11781250286911068286089/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294918691426612411614390822249839350398592398879940390486235635671289068936041530237460698266443143478235606826938773534801691290070684553813027735012068945508745977986747465814559023118488316833685607262036536257121811742779148793364783075614848 (-58822177546292268988137/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3294918691426612411614390822249839350398592398879940390486235635671289068936041530237460698266443143478235606826938773534801691290070684553813027735012068945508745977986747627675000412379595058201310581471431287871084282482304241857420141947969664 (-2941108876582654301283/775000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313763698372774124555944058840307684891891803675486667773826338539797369398686161154211625883021921619610299995360131368306591706849747565008936521122827578755222818608664162624923739255710751835828597948712182066770079145078346000084659921625216 (-59158605841480644963/15500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308315722205660679843867515755878416402321027492175712866996850128346654240090405478006390641059931849750106758758060892606752658912114965587577836049696261273575342063223238133788196406728673450731216156662222800396440491158717423481060453982336 (-94498156102236188361/24800000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3300669567358725991000859989755940162286475285350299842510243178372260008261771512951283733664171919623664548625117602212740915755431221480938025011892670135371022181625658976388515767557318603953747556951134043491203167581256270166926114574323976 (-29462422956672046954299/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295263214187955532827159158811179791843869178362318675735978790686777392687180633651679790325524037460215983542555521622182482952611128970015536816216305927903079385896669574713745278843618933446141896481549323516221285282115477822620453486108941 (-7353541293053421499407/1937500000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3306593863759957441457016685272841444190271883519140857237255408502422611972140965033052603404819367995038953147166364627139645562262033530125458743051780281381329081244918316906924438684211465436853131279971184970363407784147226824825507962200330 (-2951530398557807961723/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3275276726521064803792445552076400065974955913413805024586499231244038808778853545238144828364903431283410239532088037392900627146238374090931862772966600999661962713508289737760062409714972931904698788571308221371341995807088905338242477872398466 (-58471522939074604761483/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313884608228233415042465055277362264035532481927951574792675023192693627217951535330611457771421716603378240483084138138402039087820383437466717602500612984682631195811468795349792897948877417924596201366541959000010130522567503891884386525139215 (-5916076417889218512147/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3310656195271601305098516689041799907706750069506726817191518430783659285745724599155172198476490676591230656628098689769818994166286770972602725820518346831369636561569012929496461000834297997272297385127581532438021850644294206470970889785069839 (-14775782552637218401827/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3304675611451661100998370336125291967447261663671303892958355837486919701735287498460264967158199374939345687539261962579617879805017154536830950718446703448289093700160258065406931521762797242784897736097765535400769450545975760430901126832345359 (-14749090439005618372749/3875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313522660069798335085824481129556361291463149132969252371682873967677208555641724169466896405074838608774199728643134792020104487213094180759411707366056412544166976868340787032453354610229343895262331473682288503738498304235001300526292982567040 (-29577151684317382852827/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278985106282206768571166086278881032812830213450415000009668344148635793961459764780707952861088519842733475318698939781258402315486267895615651336831279427893059794151981438913726275992731007834463283679648790784381037320500635721254190036046099 (-11707545087585292448469/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269702657159147729013026204135869998922074632080054973367172450912752272378989672895387453161505967055298731835890107346344508818882070573482036230211141098588637488990330157235126441858301138704359050030646229550690434513426846888228007818178836 (-58372011572663691582699/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252938982358643055963467492090465351194397651248401327381179316316591110214379123075587889753481644788388224319055163315183265950595363844520551477321101933229349684895579321032393687677450961158347322935085474285549396063273006074258701551161621 (-1161454791446411910951/310000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3293491684244113658394004870743553672603645564845708796497159482447547620381929335493250960029116525440807780631846265563846696502657121119387048489927993515785703848864085391186645877589583708485409409434753360979269309120463118310814846691070230 (-7349587665520708312119/1937500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3314151120430097084429431054483233372321506054395992740435306482460114074681710334189510046687011610338385413465750080658589786493886435116277183050401154311161172815354430437406116161614153227311116284103365703815130061025977108466728979065753873 (-59165523445651210263909/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247548439675218588534900298604822645805142119406781026622649051067105954798436183193285239722029415548112201247507282196719681996043706050745776028484221835139246443783534894940378824919153088695159129203383979676808794673375626066081980730593553 (-58623637439049464151939/15500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3298420987866688481213459433153964729317815465806053291328096673072774377773848218110934521342280149157264626079941580542054398289854881395426007695713067640930071752616630685643538244095109458144850954615601166701421822717952081326652974883688725 (-58884702749535477048681/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3083820763037580096562856648539537979518289885348451358779446132089994073435315477588199771980556498627421209097437304518442817859226686082869048798460988845624411511380422993017489668608963088642115457035900114736701426802815341087277106766303509 (-58797171258302018192799/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3290938564030398830511260630443578047168829578578831560325238476426374771935014848180932110620045643154587683244728803075240942776195965314026473363559173658689223916187611303223816055542846931682355875660915536007076752132147671707898194468294936 (-58869927166905044461167/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2695216878297275578416867313397907225785011711581808141259876463633842424584159255226218158304085966750770095815617877492874910066955325551522917411373101696324877845373886556966204920184461787645542848618274028133007115748240887747734330747969817 (-59144785268580088043547/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2430393012478127852440142729684018542471240351027084757422131386524485308729602955391453867350853926283161052542422011881172975508182011513284148452131783810269056669395563763242909258757328249527560576354810281535221546147678484160428942751760513 (-29402866810918311721179/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2411348381849881363375101641867540560844605888319095131125026347855455480530261617597868060991182719830419259352347779205354558413567306509171003898909362110362854901535841139091755125531843978928753322836064846259251099971281812755312645269401881 (-59102117040955350980073/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1584466848147563335257784191262002059807887450026485147315994557546635447043998477263509047779762804575960761977902952939502465984190922437853519485397246057102035283908954826002995572845769179850447488428862431671391499492422969136215986265833757 (-7278549864175608678993/1937500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3001337554737513389684039163798115397728802235260132039403303179516944763791951871765745029632421373549161357053519315884133151992268671303014030679612882487757825486235207274837687601755458322854817856125222898082018617740665304800516139040342146 (-58525978652121399570489/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2544575674875860049326934282634550291615829379866632184046716536470634143918575787159028846566221981933988251306348210909144872846580859423175853597114414596392132752584970759035539417101597573989385265000713474585125441659079618864583678710018177 (-7383917677385534359539/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1899747813602694824356995307500399607427865257341251837947219296986871910406787538849472355581618021068906342794035933686382553673518496114050476609468528952544050967294963915930220373112065919702149694812994044655112121264256413720681107420242048 (-28945552216364234417061/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2535826979470607775439662693284909186121419629747192873363876249317569373442223247558231371802187118107207723184826348356830781631807353568160958790248998056849058190403806798163086908905808245016376246653095091512896002942774326058863960712040727 (-7308909345259609814487/1937500000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312471952904923520127613580632105574445731378482024591738936863506929700185639654976079679776572400525342599901148041070600559612645272830078008376636208009284731299843278225457102242327022337499767152786875891719403171286669743476677107487305858 (-11827109139610972654917/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292764011122194075282089230065177926847724253026679379476916523245116823663471737193623453154885893327729660551705667577789482878649665590244868446655453006657227064088614156693197056461896847001888076887354694710848699673707978805675010194403457 (-58783710765630220699287/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290423668290910215493502007586421070145213384290049353734396993117823280693143272267688122989408570017705485299168431336217198600950358348307985424609184308060784983360840345806651832762436563153374884460066924137890645116847085252760202276266114 (-1835685348611836279917/484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299445986710292517591976652541039993055358297742179209558762044757790632924322112786890855216577446115270199645968740512898988647320187960212579433149239921965357355220803759217109840068335943842944726007421555463318551854573867118326830799945857 (-58903001716749388212369/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3272563079069264819571545999304597276306191951159011658965045482526080279557083985337639577045818737625180602150205575035964517587441667842856589996877040260652816471634235201005500006624807627721697496712684366011958293067232163894216969003671682 (-5842307743823446366569/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269735241870301915008930572281887124131779993993647483256974900424163265823127539412393111860345721027046905762312386980975577956040111865087778915892646931440827534957654239531518241160977075622288983867506884261431134923517987559437316049522817 (-29186296450772981907819/7750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313775810195865174202702233302455560947959262335745219377028414319313206460899626947056041886664185560091139146553359209119641662790473678577052409449553349917567500104653804618941955756662091495177885329276382833133775840271108021319475464261903 (-231089153803895431311/60546875000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301431622430064963080412959422358330081066161755306414067580777148870868144471287350780990408729994717094046470934519990584011725943132099869907202128546365549796521770239006349890455073054918988370030019130459027433882359713933423943688693240079 (-58938450042912430804023/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3023403421030206948353227866890925475845850812468282226887442775102112320918437130233160839032882096097983306225669482363330025928976228365384264474934439708828686711346628767579294537896632945097759416161081395008008425346079645167960641725829250 (-58933054924743017626893/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309292065381449911223434163052117965327563684858381899097693125101899183620319331787435897410364706719750312871204954562844031766396808013768793169813372869656617118913671740877446263112514855860149261269069152260923564505743692133501414524080401 (-11815755552272694419421/3100000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3245080154317003372380519881361487716836030077895405251309709234686028474940531478915615436484434816008919053267659980204052880877850310465746281265706338696177757650539163263476750399716163027042809528149654760169773509187592968724305953923027217 (-11777037823761276706503/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2682004442120906554783908773521249264866996433557380115652034370287600472318712517923860167671490554084682160282780152614291572906715082450728221716389824603076284500824435656143205955418903259011321472685106970951263987463899860174159355461521681 (-59156389603646491461057/15500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313444623463388754455421349578545694649677870962669823675165692469524597971134527068408593446519640646155891196169705758648061763461558259494008842028172499079127213640978771676534253460003980616895890689546308490144167058042349128493673952596242 (-29576455890958316932971/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299286918100364818000160201387255486998748791879571387606261149726548630619955655840219992705975572235971776048016077930971085990095279747899275023843808882546612912116067852892671870133553322557164694403565103034776545076155255718353961059111205 (-58900162325244247817637/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290809188922242171089149928049482680419401357596698220598730346851586347238925465593735827578872726443049273172080933231291769188679450498216214621559710177242604918485882203337086303510926936472403729656274263226158062833755060668990737422651521 (-14687203540470765677133/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2493282859446598703424717414932632989061657465221879977750209706904202553407711249220005531459814129639834983725636496166479348769331555098113452467558007264723690322074732243127988434135653653721519980485039847038241266730013691781380142845464865 (-921882526101704616579/242187500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3176103426001636743435493226971033284122087047803948752139923399575571733594796150797296853531739198700368784130012090082590571973130753207671949870921427028924958801029081990544701603678504686568676702190544441261532516778892570150706824256630913 (-58436648610094472283879/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2509112230818559388928479257727508755707736059218720913338478843531227232451079674375239197577286381496122943028773340969693483754153847889633705362491998480183059741492832159385723907416943216766582427346990738748790701746126507895097442116370721 (-58837170644809580441799/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3083880749120544661261663229587646712662406658558717649584839825214529562125260902749646646240105208968980623100195330181668613021857268520600024467840538220348025008554076849217370172053713447850280912962354345481538412528625255636108374683455619 (-1904397935772369983607/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2615198777629795286835834961799719333588833453770396115731021493438682229932855883466402904094856108114388104117980509187826640223969977592539755581959787565237626358591818318571144349959170585716646674189056730301684800652955656675287802147512451 (-59112261811271703578823/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2872821422283814822396338808499740066858980081695949951236143852040189091336092497873897996170613413014978619904059952302334696308826077898116098322079046160582768730489142885906455499014288772560964293417964828078029256895717951239959182170022178 (-59053258756638702607947/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3176895018293159148231235142964381272429214400561614104037587720607763945603184270166260720721298917298233751385863200632720707502379404392785808946120596982887767394778231999342159451926711102411907682431718283364895563523048594107533082228449411 (-2921434943417576201823/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2318718226774305023670372104095727010438786900122970872195560271590164832537598499544465574244027719987625049654400105931989508718514413018444741377320001287150254663338889662128942393945787906846457811200942259711385348240212418196882289188163882 (-29403954645900029845947/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2977140215956258788019930317845348785771424841224208908649279809850425082720944551156363980505889090822198829462912397103025597539078052091202458938245507676050358430640664170531276516186206693236823493656559374036522492988737297773450644987334954 (-14726506403535271115571/3875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2198931541043570503654726640542694918374090958225567910088595558507589187416738578633415161890355249024738851353407736959337542247520388508377330941777633418782047454692170696417724820141769993902028358735787556258465559366450579340211687971971356 (-29435004292832413669293/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1440404787029164395919328333205333672367049721251760649834353447129023765684772393707481457194509669334913485675283991418184730653383626793674303774524946469094050720555324515493411819170659039983100420226506699799860561173898899425837061854925099 (-29338550461622008772949/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2081650335689058989862735192229039174513920417609113383313943037036636422180210732605686635428664609618872753475690295294070876335524429078212283570994400663145717422990057080296092518540436623853876809150458104470528803493662917589652200158155036 (-59156083007452675216557/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3004319329300922398968583352342128689341229548017392374055273644960442242803859286041891263132682024746626145120433864393081204639329496895747492818023678097255559833364243695265378139480472782832991319439719982413683766132001290523233371036999811 (-29415132431142695578119/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2724610631982390291889061460241812989513686238289615205690666091008427140914748900570764640433901826862097790155218725955967433210574069315438731879228713593494346832534257019758091363707369523458257229592604421960230829349127920573187241356718209 (-14733347154362520037089/3875000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3225854705891127843955387204786477738644049266574431428545687403868847839375120862630693008615767167990759574651887163427165602909276947578245644328262165678339975138318632818076057414997290560797924933878009162104925410485135305624772411449168152 (-3693340004092382833449/968750000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3289752855620189618764089683203279988886353852583153868986357101310118587055309566097567597131648337066770982226225574320150664267599765935627551446280700491276663970460953892317201262640989248584601465259181354715763520341019723866628443321663617 (-58810610887170991103901/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1307323252631178873974651109417056878677345299092925695820350456763359824646718389126949620611300045893075103425345245933498120842410188459018029385693844684677550739670205030280768710276126294075247940173905471768135107022490553686493564489101593 (-5904378362874613298577/1550000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3001136784990448457208677595180492014917624764168402238980484108566018074458520509414591998146371909712348849267255301608980143397198623233366475777010311344978855751330990758537082296027130114603412640286623083766123411046561719081864362663035009 (-59087640310515658637277/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1372203866564904126946394466585412679329525310045097663235528564126864658507452721297640070529147493314868494629198396240501873361682160652660226752382765570730387339109133068315681926234199280485114041031476411741931929621145583235549718182904089 (-7383749248533537350259/1937500000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2755649587994161692818021920658838221787728596760913211130441859958519260566080230047350348012368372501635146359240414151612778326911247855965741200217016554198473296282618622627711136213674924000841585307800648157865077923601841189346321208201516 (-14706265530171711158973/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1976983971764301021562104432809905891637753503251716089317393552405011278469486419170847648433482745183519298339099459413083061251570340176272185347867471743199625797555642213035077512495858764364711379603288538023747623386817281969929963336368428 (-5887456636854801669249/1550000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1798012641100609609639759822549299575847905263089317999233119657922893030641196251719449277353298143183174800413168462584161148017699476945061696643897666740115889078146875689214204550531477652679362086960203124802713735751751231561198117229658413 (-1476826158303299780613/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1021899155301070887234167609693753610461425928608425287665438686848323513486213387160339561185264039653627995332844253959744178903807089737317431897552109082758408253420302643174244886682033876415142429754939659230329979361202760998433754500759853 (-11739425978135518664439/3100000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2413347744302490015099682006431680252576368975257619876797132452982980014364914684472549149727361347729549768089565324454144335057037622358132917682357088634690328704992882359360705735518669901992792457267823554882163896774093786554964849080160556 (-11818982297916914892279/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1848550095519895804768899496491474819888729458258667991975130185608163039672585718597851545243046239494251506775738208945321501201808565779413200603224911300501539103573044103107911048459718460001650542339926477056443969756722739402611370182054189 (-14778022358522513772837/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1045745980526765646347426751863729089567328660562614862743306310268695721889255304971898755048782052658817593038719608078870341690175972218018977424147369950505639582296504859050580807763715903165903397271063091831016423584962555377405566036144429 (-950958853640019750681/250000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2451917519349052177780162151485192283917785657234276855167986712966617545337297424440870862351121909623488113263568546522247367859350233615237797246863240918474812357679973638585313013273764024773623666394790756556079333364580383272693160533840172 (-11826328000693157598303/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2438110561963970409038765025683439013297558416594799091055155856173349387030336118996809649987492003350410295080012216015104880394448558991049580442122053616452528356271349682777515248701895450831324814907147054160342819132149022423260705224630574 (-14673180648997016979549/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1602354057333076619958278179698072248552861431926094085765976673100563974178791017836662099717424556098474570625286605807753476331778863006165855380376959355406599681828335738397768348341851410163053066116908203707247290784270274943177999715819822 (-11693753188286875380831/3100000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1403455469724448937311011182741182393595054577209443237852413575874110204928592676046365954518830892455832989117162019055521717144162696682568197108699892489080555188611620961780736117689373347825375279957101945096852848177783875495567694216401184 (-29552274232673245374909/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 645550534102840268889903974984420648621884350162990054888262126607352595002068113257549686171739035431146576595776937407683716643424974892196696760765447170399174314515896772347302214761384283218956791440387345640842201618079282773840091445776672 (-58647944929500303518727/15500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3210860529373817367668250689433387811151187205264718607911611779649352878068421591342384516299490870572017490806805407535419845985847736790134842702629979659893464036023153222382811685997523083053091868654634412404506014705848579521765495932129411 (-29273561911343269511127/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3073124017634534683645515047688139383624787272955624216150858433666898720762264562792563213541140947960060401072926130812271287216350299370734713961122729270768601651222245898047468995959098926595802953445350739565180009457256840359107923265736997 (-1893480699428629941627/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1348733992530118494785494889988292128566422961832071284040878577057128715778359741783277544362225108825831299554653131317276186478805154744651867744916774165547490681251618114067726030645780765682058368081726716778201690563653595765043433949094177 (-59089460869150305673317/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2098161954334614720828863697474538892024347202605814401488234684214739273320835092576583497220740019916917816620336386453789506474100381526068834155741401008090336789260610361062044608044773700673972348853322795655003396558766987356319940320067714 (-29478101093953948925199/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2761544242987484437957168028788626154967794193355406884260455527885612102034807824325039977369646576737998224782543775667218035550330077747288636401038062283307542877768838916161963239487654648364433578631678792065084833302685790144843233429573918 (-922748428876690541271/242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910113476460989089848294409826781599551129558258463390943240164695605223569355317021955813249000910093950023364532977738801929922507852591277749473253966238534762899812362573490597375166487472206086542226711554979274661661627249767906772244779296 (-7325927594411642619117/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2152496504363318667949612177488442116556841351875900754973687396082021608483222254743102020223353732744317753931832596441252805810928543189941468561737992006183991480682606759233973689535091258468667745072831868564273077130960161402698167130542359 (-14534117823623967894981/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1867790260462000871718387761168955495951688325327522369702053468690768331103021562601566204961049527359898852077574500602200951363706371904147431349713124090133953235502933827809155281879913556167675878240509984060159103653652817095430623002644759 (-58816686322782515218293/15500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2605805915564622762037292510262438640358179774255813992949968554566241199245332934027629174872219578002075702001542964448298131032960704558003306082165331592668855647866856474423931856340343019222034203388669460363131994311970068187748749544018196 (-5908732173129626856069/1550000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2484816955575322514659411671319995900421833761641693282680322907569879712683532266713818281392799099478146898794712034923451896566934401459573410652723016925107125898881072617217092817310153263309009078699225639885526477316959314173138668173676834 (-58870976021726352088809/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393483781400803750301059732951734369529082873965889831936244409394661018949364688153081005051300761546961028546619156925304240892154736530245083222398506071384479979949719320307066169907971454043482142463133664041392344013917029352016443081249060 (-59008735448923130595759/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2396711230620974681827549094361161878034907934819704243866422358686289030151596201694986676472758176458037610239888595021159011251077547505378273229993431195425130788410808088197674185188446779846814498688689853655326108525177224192223986124869908 (-58804672850926527179793/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2143991191484866655362404418437807364504601939151244585243969932322951772127362240146039488194853637783854519655507285082913900564751594229872168292602016912732813263290612113357702558099194786690980630035676269916021267345077060477451738244964482 (-11714572590935349684483/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1957232896263208810216012362420047298086827667450782353065256707777823863064806479497082580088047459002864494058151553633618242288227661735604073840636882326445797613538519603626202420947023703236923799476879275791569724710735878380317357690605847 (-2362681591601867022807/620000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤669) (j : Fin n) :
    Fin 669 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[742169967949796488319532, 489799572965677338665729, 664286207174465156510866, 824170140012582123678442, 369469879631327937184003, 369596502815003249135609, 452530485400455891698641, 730685951101548472737281, 744181293573769898069140, 548203876535599060449274, 728416875428691505993321, 713764031645533528659398, 876171489851258893808838, 159250641914457452877989, 483840032426471627316312, 455971127568035556234808, 354558010929315577733861, 362390185026793445384179, 1030532640800573927421411, 675516383217921547862371, 300268648030156906171463, 622867809657984740994817, 354178807840955122478447, 744852059707393818781188, 679176386533059941266644, 479235155877138895945930, 741660430712505689093662, 742921150378565028122184, 743897800982260442859796, 356096422563994278754547, 489379658120651063317994, 695999907174321916946473, 821785214656263518496326, 784387359082609272066224, 337735787427726177974828, 347226691184391887157501, 495061579534733418939881, 764118945228244401551373, 663917056053973342964806, 729146062244331498408608, 267594528754081264930637, 553899811867769380986064, 697117195615688084192538, 518445457887517067992842, 800725532162144204565084, 264126234214123661363278, 808059882318269553767880, 796754045983303833043396, 263436481052700401686766, 439059335644635716412292, 817268104240683368039208, 266444939566202764000124, 812391638547863855416441, 742593648582561445535362, 399657649815512627581870, 707840158125716856676900, 801845490630880453166802, 257185071876461641675114, 813230226223736346773742, 427684072887725962632199, 820519792662608067891261, 256772704302964682978237, 257917735495466689142067, 853199240666419449386865, 856934007819030020421795, 366769338593714950979247, 872044251100264733758227, 217789311127015204965872, 370032340715373570411115, 878797358733489577721158, 882113453088472417525827, 223453452326578078064293, 224267504954857297928660, 196731326840815010049610, 511079046130579716218053, 763373329130660995097498, 962123030707214695968818, 955260823994509872690641, 581133871755137705107678, 734588427727914975912103, 276830242921713585351423, 122439081349552676667289, 502246946400129980621797, 485916155643914107046495, 927864458663207351369582, 1131961698827702228573229, 789079641698954400382470, 985969843317766665997885, 177390599942972259864820, 979449207181015313212989, 197191358426936667882321, 146626580886726860258439, 593120255336998589797858, 134811406140189583527536, 1334892152417390631023191, 535842088801029769269631, 759208575883372690111977, 803447722988254988347922, 140851292749162536299341, 793567600433240554478943, 79618153708405284018411, 1058819659688818923636267, 723858115848177131902780, 357486737228320556723061, 359748031177778951617343, 449836433208430155098688, 627785936550072871134328, 700174568991191959542410, 703721417674243460395577, 222591246785495511975971, 604998071012506076468732, 785949004353981030904448, 869326342224518929050876, 961183435093059294042166, 497174507652085059550482, 633264247356089234974964, 257880893432220478885783, 749701698844697865924093, 392639024115339743954613, 817477126057693031051731, 405489055232720163719247, 816486261862862891775147, 182472460360429894215815, 780810560019757094680407, 543529210924234893308070, 82275824800903952234, 537204734616844807122423, 743293437023995339590564, 740897407994504904132327, 188137917166083387449431, 212969576302509407124963, 352499828359968131359868, 524405517709414757927463, 890882443171334172273253, 938655984009056316053570, 1091443032505392991211446, 305841276632431248653547, 1072329877775730833283487, 62375566443174264899207, 263766973340159937872842, 1055361669798026470490809, 1082946303477912477097663, 104633705919006163351971, 199374454018812880429344, 1221281431140406911364671, 1131154166566839086949320, 38382982665281256805343, 1150160838223222692302893, 43388751131609187240126, 241112823379350158148852, 104790050653886968076023, 1054717254303906712011522, 50415879211796076470647, 1116041801745612878575111, 1100807205102139317172706, 493098497547547771191118, 494669660494731793688543, 864332912741603916215341, 27884280445522603164673, 577613750236442437334882, 1455877750821049615030568, 2848352939257970890293, 867840068742126660182822, 877284621228256141347624, 1409271836092112006593329, 45308745018029818594319, 979114881655917625140873, 1261837530800317406768030, 5521946841731310727865, 724687320228332644226395, 561092849571370388071060, 174724199563129466133465, 336437990548601073698027, 734576954479393592163046, 708610416844942375778037, 162018302228973181678836, 337667581153761219404422, 758180266053651957357073, 662263296868996917021364, 178767477458683781100911, 625659822082558858748833, 513747001846107281416054, 255545128777598632691973, 257715683361843384609129, 654695474025366802840401, 347869762621478087151877, 173267392422846419323572, 864664870035584579414349, 1047772991730950353084204, 970948181527351101886001, 231518406093372482300840, 828274661740661071810778, 232744718844992042751917, 25724932716619751550812, 31369833787987361012018, 667774179249018548340882, 134633964656811112404263, 616241084539643117728636, 47954933516929643876792, 224535143733634802335387, 781249497972080340113079, 103536774580375127342513, 767131584907650097713698, 704364826797727186700932, 1047659663344409762093967, 81274905524825411723, 758839791204543662636429, 280743630281226159844261, 818741808876576351631684, 14723555777859298066741, 1086278984846710624163909, 412282249281374440070027, 2067380576492882494685, 430772209875134514327985, 426557633132816774180579, 1247163726438177714577532, 1144445820201568494554835, 568985343919669931131270, 470050843052592209900423, 610798509512162750824320, 102017029437383320, 443938285347826548414710, 1111057772083915975985185, 1030558288602227822426461, 329924437252473794075319, 731615838060762818543481, 66481115748096463, 87112001015065731525, 1119153784821321935447954, 15496861690037836225097, 537111874567057830095694, 336900895929396708030557, 866885697166748018449573, 41260946489958225614284, 418081407861230651166259, 917947257339302775502360, 6817380898925315369310, 436866463276007185407191, 472212586263498624156047, 590996849198043963622719, 9463227796716619236313, 971194306562105901905450, 607811506523459352499246, 584270380815647863317926, 873041186959241105130242, 877748397322561585124361, 12151840118870099097857, 526043463241847942952367, 633614592389057493218334, 336491927676773045661591, 240991356626292699343464, 744971148133800024060086, 53798931983624046004844, 239971146158033717656070, 437069196820001551527059, 51347568418468492751379, 46992371577896720160809, 1125807137422593249921172, 1119994809785696641092647, 268915701669571008763999, 1072897584496139885646485, 101035110435632865084525, 92533394812934586602065, 1037441411098198084283692, 1120619527505371526430707, 1119165567341286243169694, 1127542442789520533170838, 988033000338324688464620, 1048467974199993182886668, 76869028996584878860872, 328667426020171489814122, 1228823429555247288461407, 18046900752337726431772, 227369544322912269173554, 1209842936593429220816406, 1296927021779982568748425, 1188052753143279285976414, 1166285814878079117225446, 52615216488932947436952, 1121641001855100594946059, 1005493920215834102893324, 268411046325333888876433, 1060649436775651280764059, 79257989739945858238895, 291425053162493669024355, 1120805381914807312925132, 1066257836570850418693998, 33176134156831726872766, 381809577046697984406755, 26990527859924629598033, 13650883458310476780950, 319765700731377189063209, 1119995169913920892056907, 472579267877093953493100, 1488119022886760514323474, 289331592744282082611, 6979178442851106744205, 1248024310283501970714049, 997686282111879807845652, 39336607473047741808772, 877099104115088556270550, 857079331116103402308016, 171077231719589284190774, 793704389542543857072696, 983540041965352142055765, 169258065520329986580619, 847920558907912276297400, 928554657309300979019876, 70087744539485859399432, 270932863094845863380457, 979665834847901452619257, 18904136463399205698570, 860067535356620251572129, 30345800793586649387619, 894173571239783061519671, 26520317566774652428320, 235639503196727804268096, 851262349400599555342589, 913054660485911942716733, 947849573159599743350895, 255468690516163683406541, 807045258201192126950023, 909545846058261379957909, 16670660701478660781, 861304590149640013945254, 405302695068675873188596, 53496462340062172402827, 628662840641960763962675, 49486674265341144162341, 82217448844862033725143, 610890094075297705070003, 759178238414368159723233, 235685080750117286681058, 736396012298960129035466, 205504462704648601550086, 251312255345301105810758, 520537844363445367790577, 1725857680734630598185, 26136914772864566782428, 387412649241642096924524, 613397493655891270317343, 600033944323846119215851, 1116927299224443985725504, 432491355431630156764727, 507475948874957427091665, 41220964294096532047902, 298046134123316474399380, 366030978992772021878973, 508276671811042718088331, 866829767826047463361044, 64840415713161583524080, 505720140659068287966036, 835910593023037253028741, 375771436541308347422976, 87306154649096513666243, 1436624124045076415102277, 1257809016142521126769, 1486717934840630931261797, 94093172061286360896969, 1369627822256339806970966, 1381853993592146704133352, 2523048843795036587513, 110939606839693903149467, 1334951005943216526600220, 1186204205797875699933717, 142211305267066278074442, 1305640189840856000410490, 134921401253874872488657, 1269955215307658670491765, 1398308942306830643936869, 1241666466405717295519, 1360702480547301602881528, 1450885910760239501186, 1411250431889504275511408, 47529944892148856034, 65302760100775480538865, 1422055915818716405471903, 1449577323173706372576393, 32245402242577005448115, 60650865051908553682023, 18021357735636807910, 1691692821351579617928107, 1665107585633584606512447, 1517192549841224331855298, 31928366166431044452676, 1593620795802333788101467, 1535815709226157234185136, 1307406086982374101578186, 1418964917811843279095555, 1512552185518391881642284, 1543550749729139553134504, 177927428083082498700896, 112386326776119430765516, 51401964829222043717, 64823720134982136985925, 1516897220501140632602752, 1517969671609718002776774, 1638146355291724747637240, 112335399806702222475887, 1603149369236516279160370, 1041519929341841670718230, 112413146455179303048631, 1122602245097949914636299, 16580352129640919066531, 51339256726381412102448, 1219517784826382707505583, 1250320064675116788614164, 1120401101840609393035764, 971385366928552612588715, 1193509205501589459948207, 1428265679278636452320809, 1358867407398250107947927, 802442983494019707939, 37903200872158630713133, 1262626057035703900378946, 2051741142222089345973, 976567136904635549820759, 1378086338682120888022722, 3444109054909486710155, 1313382420425410349896408, 103991506915699185067167, 2105097822855977600317, 87901532995110468789, 772008298324950171028861, 1008033210604914969935923, 127809367808781523631516, 1087254644543631331729936, 128063407326582786397983, 1025078278022606583765005, 1237536467471373722035455, 741822375590743062500, 1129126506348821221672068, 1056167058317464736721549, 114090683187479386531881, 1112415377965111994867801, 1132174736177722224445963, 92050319899259405814931, 1174063707101029953920979, 1029857659972118572691741, 282509908513216234488, 147457925217433580864564, 1118983512722785240742863, 701651257090175708849, 1394004365723285649614675, 1166129769681171271780896, 80732227935840640308, 78113716039732074674414, 1497799167938602486214559, 1278023399652534413074435, 1275880190662563768374836, 39081981636905201919, 85493925569475684536262, 769313447954218491081, 1421798868324989041477409, 77921358064335940653458, 1233177779794802274723565, 172027332005761681374857, 1248133819819394095644674, 1315328350799647920078967, 1251072090194693149830175, 88892447244000203827, 2043248588520384513, 990769310007986494126752, 1189023462168639791692279, 146026212857465527989753, 1359497174416159074, 241306763341631857645023, 1115713485244272468823137, 1213269775841667237776334, 1184442504745247634820922, 1216434977571102352047775, 112108416750787204516749, 1462885588064119933057759, 1362293981119523452624, 1391039772101349314423837, 1294435705191533090719240, 1276688081454932253408863, 328634641108772514567276, 1634042692111386492635114, 14934989293705095087439, 1078584517611746846147078, 232041217912767117509083, 1371391410799934418965939, 3867570406794709263222, 348545416548217984445246, 367217538442543329534582, 1597729087518549274310904, 1137876946496221794440019, 1630603148967083265473067, 5172645283825155081738, 328845931995939880638831, 1715732332828496289634315, 277922164381087653510279, 653121753920513763851918, 89251369470031812736, 311565495025079832897207, 1655098569620583089846461, 1218874526914753406506286, 1631736326684699373042073, 1219712016006119423865625, 20884461170578631962520, 334121953095579006799700, 14372687784684478392152, 1728633596525180746555549, 368991271996368694095845, 745000265911910794366205, 111825114997641581824, 320519603386670137578024, 742947056873058167822645, 1067234180627851885012303, 1144854008436937380858291, 336695361628465742584901, 174313880214672929301355, 6439339734959502246, 1319129100655958414616012, 1297753089284497071566132, 283352439407082357717260, 254801744177470738829435, 270277645761213677404757, 1125843833052693522291631, 1187348083009577405643099, 1569460416290526389337, 257635267034855744005491, 254016101652292654038843, 65797236934752208488, 1415914374981054515011782, 251954948870541994823593, 106060043204349582923, 855367116974000961848919, 1251029234005227346779559, 143980459692246342082, 1227189177150797089206622, 1419302649153249486277010, 93323646173872887005, 922827400002611567595076, 236645412621214019433228, 1348169121828833999276394, 252912234148098050768734, 1290192107675704451793283, 1150332961665708196154145, 199564196116147936030883, 227861248944236878174912, 110275890269065874222, 348670452205472636229209, 1020560771416323090571284, 6458549526003628672831, 1221713921165729688796479, 1254737371780595600733453, 1266291969114777841850797, 339830083158909415654765, 7924958717725662214450, 1118854079270028799248468, 1215230913136190540515422, 312606005626102369004672, 314854832848554105193507, 38865615267329274670, 313177691936516974797770, 1386891596801833661631877, 321661699351876019810773, 377541828787325727383320, 1248630364583436603330936, 1317705656970659209993245, 12269185959901061597541, 466516324384889912288493, 444917006635863989290317, 2638613498855256948034, 305244996122883344340, 1428691267297923741262880, 435534080952950971527047, 1475786453718517842718398, 1486431920091786818035173, 1556244613618276931739854, 856183577360071534144118, 8195801859459253465365, 794718899957475301062010, 1665614079400836518338030, 331260600494930000429571, 1559359789407183345359374, 1583065566786206940205443, 357383008602294285482824, 7060424607889823187299, 1040850473767970003518599, 1064554522099901437862343, 1075552060013096460811761, 697757679073543336821364, 317555480079575485873007, 7792872751182722592209, 320937521404558230378010, 7288884015937665198535, 1733227953141124744770601, 1151041215927588901411714, 319700687938312973972253, 1456674187737294618327186, 1747151636171130657988, 327276031192478431858607, 343650362575097695813361, 421862846493505878390259, 1528944855689257581855884, 34137958740743448786148, 405281511143145798217877, 1442619318136105256414400, 1332484147344732091804171, 46082207800014419186910, 1511678018617631278335321, 1446197317792601242833918, 1334717503399315008531372, 596422007280495141413942, 72312812644980698137481, 57333479249400767569794, 1614900376106731627543406, 1660695806397195103526481, 24807725021376613981751, 1362032642769036640660022, 565019829721462566830031, 57473774362953210524249, 1228675023045442762937493, 13984351310920194189351, 1537075330212782464311313, 1047645054215920907058530, 550766296770175751940677, 1337683967495561885603650, 20625556184292553494786, 59405872478776623585969, 1174100551137521564211313, 113169033953305161096189, 107769487744354021937010, 1135710571062125269406889, 1106816209798925358288361, 1102457342770257968859361, 1076227670959292969806494, 1033048977191704432369824, 130943552827354582482279, 79868643101472261072786, 1127053283399800497487202, 1062673169223084656635366, 1090576847015892806302216, 68167157654923189805371, 242776955590400698448920, 1012231417953148754914470, 584850210837944464539974, 46571857264453370459758, 67342368902061672082938, 117880176497128972091769, 64881457638365502193482, 1089331885024606322780025, 1076893537327838034661697, 189599154124497751780525, 1002299083487258238514492, 178744110426395485322367, 1257194971579851890135062, 23852961925337492362935, 23129179121716998231994, 1250186884686807996946669, 46211172697975355034568, 119625429621762062795680, 42898395354097446500, 313797622800219454266693, 359039937650250354690418, 1425521780312942193105183, 764463536762630641177530, 10255891745772842031480, 808343819587473749080306, 10271368434221052383610, 409755513232278260051265, 900894833906074562086107, 1168023695455400335263909, 84153673704858501858, 1089377731535660647743686, 4671231250205766373850]

private def directSupportCoeff (j : Fin 669) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 669) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 669) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^63 ≤ (100000000:ℕ)^20 * (directSupportUpper j i)^43) ∧
  directSupportUpper j 0 + directSupportUpper j 1 + directSupportUpper j 2 ≤ 100000000

private theorem supportThrough64 : ∀ j : Fin 64,directSupportValid (supportIndex 0 (by decide) j) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,directSupportValid (supportIndex 64 (by decide) j) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,directSupportValid (supportIndex 128 (by decide) j) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,directSupportValid (supportIndex 192 (by decide) j) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,directSupportValid (supportIndex 256 (by decide) j) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,directSupportValid (supportIndex 320 (by decide) j) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,directSupportValid (supportIndex 384 (by decide) j) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,directSupportValid (supportIndex 448 (by decide) j) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,directSupportValid (supportIndex 512 (by decide) j) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,directSupportValid (supportIndex 576 (by decide) j) := by
  decide +kernel

private theorem supportThrough669 : ∀ j : Fin 29,directSupportValid (supportIndex 640 (by decide) j) := by
  decide +kernel

private theorem support_checked : ∀ j,directSupportValid j := by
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
  by_cases h669 : j.val<669
  · let offset : Fin 29 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough669 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 669 48 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3312352163067514507158043815103597863483939059517161809299696495407020797723965688177944371092107612851376203357491782522711579673200187309173938261396009082579768674841666181979770858315634512218353433973028577175128033273368106980973624611590400 (-11826681617553864045597/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312390634385159996266594563417595442620533376132871306918330037674867088565930520466050394737436332417181149254589562840673648111659014137845299353270505159327562365918818837249885324876843234016840007120884745429790130621412167514346278183522564 (-59134093938065188847829/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313431678138493283516955134540612826376265433733305452472388168994090734017800722160018190762164108407892209108460978817435683040618168896524460057711294672084548873128918609660380877065160083826071251446478187541296411949801389021343681614467331 (-3697042502290856645133/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3304815301144643839592155025181422392672067188670829539733523636263431195615021225717839885627523827660009865430234962822011819051595032413669510149926565858714098275825244249739890067493763276745038811788562152587346675418476003746944904716001410 (-58998856220946320436177/15500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 669 48 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3312350287688455019052100901257159041479307740617057642435300297462034865364603247854311872045218833365002035014771865972585143850142606180795975359060842207834368057158997289118188116476166810622221891367119609357079678389074112367915767421227264 (-1478334321227674415979/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312264853753533366023225424389526650300827908771689030718205086896434192103358263464137468090496821957390211158419055512904389039088340473192336504075912175361710054931723586776714851145456779231990881222842238828516785175410261575722733832524036 (-118263697473323370807/31000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311778010559139227211103610238357966904758493956430967232513420693936702032199204163186445570079111989991291243814950418951930912892311866911006336555323535533401081749728932234224045281228134574906381993758106611351091203759014823519027645141251 (-5912315846166413554479/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299408270753656551723911525497942584016381372595050934267840280171325850880381824827029499873289545167231995704478673329493177918980005073028185716453079311861571405867266635240986143510110165862810176832616699198900865005872490629881449013334146 (-1178046559283719120977/310000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 669 48 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 669 48 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3303596539178515303465517048276620971937563283351752390098318945240272874169586291919284483355189476745781103459938309407478141285913222061071091864007789036797075619009965406803515177178779229819410403808959358756893333944758270594068382684303624 (-29488549272461478912123/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3303596539178515303465517048276620971937563283351752390098318945240272874169586291919284483355189476745781103459938309407478141285913222061071091864007789036671129040472846596544157696516128423907547152598761172352184686370066059342693563648987400 (-58977098598161488918581/15500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 669 48 4 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 669 48 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3299628028713696463038883669917543872542856043233696677167923323955260203825861220403910301304141887963969458860519476227476918468068859812575698362799381453327975994116043184734799834891773612856819433192735580868858744115615504808586852922110080 (-3681640708123338625599/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299628028713696463038883669917543872542856043233696677167923323955260203825861220403910301304141887963969458860519476227476918468068859812575698362799381453327975994116043344892122418305640424538746470582016143015162628702193702563009773254029440 (-11781250286911068286089/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294918691426612411614390822249839350398592398879940390486235635671289068936041530237460698266443143478235606826938773534801691290070684553813027735012068945508745977986747465814559023118488316833685607262036536257121811742779148793364783075614848 (-58822177546292268988137/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3294918691426612411614390822249839350398592398879940390486235635671289068936041530237460698266443143478235606826938773534801691290070684553813027735012068945508745977986747627675000412379595058201310581471431287871084282482304241857420141947969664 (-2941108876582654301283/775000000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 669 48 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313763698372774124555944058840307684891891803675486667773826338539797369398686161154211625883021921619610299995360131368306591706849747565008936521122827578755222818608664162624923739255710751835828597948712182066770079145078346000084659921625216 (-59158605841480644963/15500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308315722205660679843867515755878416402321027492175712866996850128346654240090405478006390641059931849750106758758060892606752658912114965587577836049696261273575342063223238133788196406728673450731216156662222800396440491158717423481060453982336 (-94498156102236188361/24800000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree4 packedTree7

private theorem packedTree8OK : packedTree8.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 669 48 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3300669567358725991000859989755940162286475285350299842510243178372260008261771512951283733664171919623664548625117602212740915755431221480938025011892670135371022181625658976388515767557318603953747556951134043491203167581256270166926114574323976 (-29462422956672046954299/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3295263214187955532827159158811179791843869178362318675735978790686777392687180633651679790325524037460215983542555521622182482952611128970015536816216305927903079385896669574713745278843618933446141896481549323516221285282115477822620453486108941 (-7353541293053421499407/1937500000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 669 48 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3306593863759957441457016685272841444190271883519140857237255408502422611972140965033052603404819367995038953147166364627139645562262033530125458743051780281381329081244918316906924438684211465436853131279971184970363407784147226824825507962200330 (-2951530398557807961723/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3275276726521064803792445552076400065974955913413805024586499231244038808778853545238144828364903431283410239532088037392900627146238374090931862772966600999661962713508289737760062409714972931904698788571308221371341995807088905338242477872398466 (-58471522939074604761483/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313884608228233415042465055277362264035532481927951574792675023192693627217951535330611457771421716603378240483084138138402039087820383437466717602500612984682631195811468795349792897948877417924596201366541959000010130522567503891884386525139215 (-5916076417889218512147/1550000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 669 48 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3310656195271601305098516689041799907706750069506726817191518430783659285745724599155172198476490676591230656628098689769818994166286770972602725820518346831369636561569012929496461000834297997272297385127581532438021850644294206470970889785069839 (-14775782552637218401827/3875000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3304675611451661100998370336125291967447261663671303892958355837486919701735287498460264967158199374939345687539261962579617879805017154536830950718446703448289093700160258065406931521762797242784897736097765535400769450545975760430901126832345359 (-14749090439005618372749/3875000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 669 48 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 669 48 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313522660069798335085824481129556361291463149132969252371682873967677208555641724169466896405074838608774199728643134792020104487213094180759411707366056412544166976868340787032453354610229343895262331473682288503738498304235001300526292982567040 (-29577151684317382852827/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278985106282206768571166086278881032812830213450415000009668344148635793961459764780707952861088519842733475318698939781258402315486267895615651336831279427893059794151981438913726275992731007834463283679648790784381037320500635721254190036046099 (-11707545087585292448469/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269702657159147729013026204135869998922074632080054973367172450912752272378989672895387453161505967055298731835890107346344508818882070573482036230211141098588637488990330157235126441858301138704359050030646229550690434513426846888228007818178836 (-58372011572663691582699/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252938982358643055963467492090465351194397651248401327381179316316591110214379123075587889753481644788388224319055163315183265950595363844520551477321101933229349684895579321032393687677450961158347322935085474285549396063273006074258701551161621 (-1161454791446411910951/310000000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3293491684244113658394004870743553672603645564845708796497159482447547620381929335493250960029116525440807780631846265563846696502657121119387048489927993515785703848864085391186645877589583708485409409434753360979269309120463118310814846691070230 (-7349587665520708312119/1937500000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3314151120430097084429431054483233372321506054395992740435306482460114074681710334189510046687011610338385413465750080658589786493886435116277183050401154311161172815354430437406116161614153227311116284103365703815130061025977108466728979065753873 (-59165523445651210263909/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247548439675218588534900298604822645805142119406781026622649051067105954798436183193285239722029415548112201247507282196719681996043706050745776028484221835139246443783534894940378824919153088695159129203383979676808794673375626066081980730593553 (-58623637439049464151939/15500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3298420987866688481213459433153964729317815465806053291328096673072774377773848218110934521342280149157264626079941580542054398289854881395426007695713067640930071752616630685643538244095109458144850954615601166701421822717952081326652974883688725 (-58884702749535477048681/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3083820763037580096562856648539537979518289885348451358779446132089994073435315477588199771980556498627421209097437304518442817859226686082869048798460988845624411511380422993017489668608963088642115457035900114736701426802815341087277106766303509 (-58797171258302018192799/15500000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3290938564030398830511260630443578047168829578578831560325238476426374771935014848180932110620045643154587683244728803075240942776195965314026473363559173658689223916187611303223816055542846931682355875660915536007076752132147671707898194468294936 (-58869927166905044461167/15500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 669 48 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2695216878297275578416867313397907225785011711581808141259876463633842424584159255226218158304085966750770095815617877492874910066955325551522917411373101696324877845373886556966204920184461787645542848618274028133007115748240887747734330747969817 (-59144785268580088043547/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2430393012478127852440142729684018542471240351027084757422131386524485308729602955391453867350853926283161052542422011881172975508182011513284148452131783810269056669395563763242909258757328249527560576354810281535221546147678484160428942751760513 (-29402866810918311721179/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2411348381849881363375101641867540560844605888319095131125026347855455480530261617597868060991182719830419259352347779205354558413567306509171003898909362110362854901535841139091755125531843978928753322836064846259251099971281812755312645269401881 (-59102117040955350980073/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1584466848147563335257784191262002059807887450026485147315994557546635447043998477263509047779762804575960761977902952939502465984190922437853519485397246057102035283908954826002995572845769179850447488428862431671391499492422969136215986265833757 (-7278549864175608678993/1937500000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3001337554737513389684039163798115397728802235260132039403303179516944763791951871765745029632421373549161357053519315884133151992268671303014030679612882487757825486235207274837687601755458322854817856125222898082018617740665304800516139040342146 (-58525978652121399570489/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2544575674875860049326934282634550291615829379866632184046716536470634143918575787159028846566221981933988251306348210909144872846580859423175853597114414596392132752584970759035539417101597573989385265000713474585125441659079618864583678710018177 (-7383917677385534359539/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1899747813602694824356995307500399607427865257341251837947219296986871910406787538849472355581618021068906342794035933686382553673518496114050476609468528952544050967294963915930220373112065919702149694812994044655112121264256413720681107420242048 (-28945552216364234417061/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2535826979470607775439662693284909186121419629747192873363876249317569373442223247558231371802187118107207723184826348356830781631807353568160958790248998056849058190403806798163086908905808245016376246653095091512896002942774326058863960712040727 (-7308909345259609814487/1937500000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 669 48 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree22 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree21 packedTree28

private theorem packedTree29OK : packedTree29.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 669 48 4 :=
  .split 2 false packedTree20 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3312471952904923520127613580632105574445731378482024591738936863506929700185639654976079679776572400525342599901148041070600559612645272830078008376636208009284731299843278225457102242327022337499767152786875891719403171286669743476677107487305858 (-11827109139610972654917/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3292764011122194075282089230065177926847724253026679379476916523245116823663471737193623453154885893327729660551705667577789482878649665590244868446655453006657227064088614156693197056461896847001888076887354694710848699673707978805675010194403457 (-58783710765630220699287/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290423668290910215493502007586421070145213384290049353734396993117823280693143272267688122989408570017705485299168431336217198600950358348307985424609184308060784983360840345806651832762436563153374884460066924137890645116847085252760202276266114 (-1835685348611836279917/484375000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3299445986710292517591976652541039993055358297742179209558762044757790632924322112786890855216577446115270199645968740512898988647320187960212579433149239921965357355220803759217109840068335943842944726007421555463318551854573867118326830799945857 (-58903001716749388212369/15500000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3272563079069264819571545999304597276306191951159011658965045482526080279557083985337639577045818737625180602150205575035964517587441667842856589996877040260652816471634235201005500006624807627721697496712684366011958293067232163894216969003671682 (-5842307743823446366569/1550000000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3269735241870301915008930572281887124131779993993647483256974900424163265823127539412393111860345721027046905762312386980975577956040111865087778915892646931440827534957654239531518241160977075622288983867506884261431134923517987559437316049522817 (-29186296450772981907819/7750000000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3313775810195865174202702233302455560947959262335745219377028414319313206460899626947056041886664185560091139146553359209119641662790473678577052409449553349917567500104653804618941955756662091495177885329276382833133775840271108021319475464261903 (-231089153803895431311/60546875000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301431622430064963080412959422358330081066161755306414067580777148870868144471287350780990408729994717094046470934519990584011725943132099869907202128546365549796521770239006349890455073054918988370030019130459027433882359713933423943688693240079 (-58938450042912430804023/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3023403421030206948353227866890925475845850812468282226887442775102112320918437130233160839032882096097983306225669482363330025928976228365384264474934439708828686711346628767579294537896632945097759416161081395008008425346079645167960641725829250 (-58933054924743017626893/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309292065381449911223434163052117965327563684858381899097693125101899183620319331787435897410364706719750312871204954562844031766396808013768793169813372869656617118913671740877446263112514855860149261269069152260923564505743692133501414524080401 (-11815755552272694419421/3100000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3245080154317003372380519881361487716836030077895405251309709234686028474940531478915615436484434816008919053267659980204052880877850310465746281265706338696177757650539163263476750399716163027042809528149654760169773509187592968724305953923027217 (-11777037823761276706503/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2682004442120906554783908773521249264866996433557380115652034370287600472318712517923860167671490554084682160282780152614291572906715082450728221716389824603076284500824435656143205955418903259011321472685106970951263987463899860174159355461521681 (-59156389603646491461057/15500000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 669 48 4 :=
  .split 2 false packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 669 48 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3313444623463388754455421349578545694649677870962669823675165692469524597971134527068408593446519640646155891196169705758648061763461558259494008842028172499079127213640978771676534253460003980616895890689546308490144167058042349128493673952596242 (-29576455890958316932971/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3299286918100364818000160201387255486998748791879571387606261149726548630619955655840219992705975572235971776048016077930971085990095279747899275023843808882546612912116067852892671870133553322557164694403565103034776545076155255718353961059111205 (-58900162325244247817637/15500000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 669 48 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290809188922242171089149928049482680419401357596698220598730346851586347238925465593735827578872726443049273172080933231291769188679450498216214621559710177242604918485882203337086303510926936472403729656274263226158062833755060668990737422651521 (-14687203540470765677133/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2493282859446598703424717414932632989061657465221879977750209706904202553407711249220005531459814129639834983725636496166479348769331555098113452467558007264723690322074732243127988434135653653721519980485039847038241266730013691781380142845464865 (-921882526101704616579/242187500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3176103426001636743435493226971033284122087047803948752139923399575571733594796150797296853531739198700368784130012090082590571973130753207671949870921427028924958801029081990544701603678504686568676702190544441261532516778892570150706824256630913 (-58436648610094472283879/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2509112230818559388928479257727508755707736059218720913338478843531227232451079674375239197577286381496122943028773340969693483754153847889633705362491998480183059741492832159385723907416943216766582427346990738748790701746126507895097442116370721 (-58837170644809580441799/15500000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 669 48 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3083880749120544661261663229587646712662406658558717649584839825214529562125260902749646646240105208968980623100195330181668613021857268520600024467840538220348025008554076849217370172053713447850280912962354345481538412528625255636108374683455619 (-1904397935772369983607/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2615198777629795286835834961799719333588833453770396115731021493438682229932855883466402904094856108114388104117980509187826640223969977592539755581959787565237626358591818318571144349959170585716646674189056730301684800652955656675287802147512451 (-59112261811271703578823/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2872821422283814822396338808499740066858980081695949951236143852040189091336092497873897996170613413014978619904059952302334696308826077898116098322079046160582768730489142885906455499014288772560964293417964828078029256895717951239959182170022178 (-59053258756638702607947/15500000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3176895018293159148231235142964381272429214400561614104037587720607763945603184270166260720721298917298233751385863200632720707502379404392785808946120596982887767394778231999342159451926711102411907682431718283364895563523048594107533082228449411 (-2921434943417576201823/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2318718226774305023670372104095727010438786900122970872195560271590164832537598499544465574244027719987625049654400105931989508718514413018444741377320001287150254663338889662128942393945787906846457811200942259711385348240212418196882289188163882 (-29403954645900029845947/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2977140215956258788019930317845348785771424841224208908649279809850425082720944551156363980505889090822198829462912397103025597539078052091202458938245507676050358430640664170531276516186206693236823493656559374036522492988737297773450644987334954 (-14726506403535271115571/3875000000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 669 48 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2198931541043570503654726640542694918374090958225567910088595558507589187416738578633415161890355249024738851353407736959337542247520388508377330941777633418782047454692170696417724820141769993902028358735787556258465559366450579340211687971971356 (-29435004292832413669293/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1440404787029164395919328333205333672367049721251760649834353447129023765684772393707481457194509669334913485675283991418184730653383626793674303774524946469094050720555324515493411819170659039983100420226506699799860561173898899425837061854925099 (-29338550461622008772949/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2081650335689058989862735192229039174513920417609113383313943037036636422180210732605686635428664609618872753475690295294070876335524429078212283570994400663145717422990057080296092518540436623853876809150458104470528803493662917589652200158155036 (-59156083007452675216557/15500000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 669 48 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3004319329300922398968583352342128689341229548017392374055273644960442242803859286041891263132682024746626145120433864393081204639329496895747492818023678097255559833364243695265378139480472782832991319439719982413683766132001290523233371036999811 (-29415132431142695578119/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2724610631982390291889061460241812989513686238289615205690666091008427140914748900570764640433901826862097790155218725955967433210574069315438731879228713593494346832534257019758091363707369523458257229592604421960230829349127920573187241356718209 (-14733347154362520037089/3875000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 669 48 4 :=
  .split 2 false packedTree42 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 3225854705891127843955387204786477738644049266574431428545687403868847839375120862630693008615767167990759574651887163427165602909276947578245644328262165678339975138318632818076057414997290560797924933878009162104925410485135305624772411449168152 (-3693340004092382833449/968750000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 669 48 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3289752855620189618764089683203279988886353852583153868986357101310118587055309566097567597131648337066770982226225574320150664267599765935627551446280700491276663970460953892317201262640989248584601465259181354715763520341019723866628443321663617 (-58810610887170991103901/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1307323252631178873974651109417056878677345299092925695820350456763359824646718389126949620611300045893075103425345245933498120842410188459018029385693844684677550739670205030280768710276126294075247940173905471768135107022490553686493564489101593 (-5904378362874613298577/1550000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3001136784990448457208677595180492014917624764168402238980484108566018074458520509414591998146371909712348849267255301608980143397198623233366475777010311344978855751330990758537082296027130114603412640286623083766123411046561719081864362663035009 (-59087640310515658637277/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1372203866564904126946394466585412679329525310045097663235528564126864658507452721297640070529147493314868494629198396240501873361682160652660226752382765570730387339109133068315681926234199280485114041031476411741931929621145583235549718182904089 (-7383749248533537350259/1937500000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 669 48 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2755649587994161692818021920658838221787728596760913211130441859958519260566080230047350348012368372501635146359240414151612778326911247855965741200217016554198473296282618622627711136213674924000841585307800648157865077923601841189346321208201516 (-14706265530171711158973/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1976983971764301021562104432809905891637753503251716089317393552405011278469486419170847648433482745183519298339099459413083061251570340176272185347867471743199625797555642213035077512495858764364711379603288538023747623386817281969929963336368428 (-5887456636854801669249/1550000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1798012641100609609639759822549299575847905263089317999233119657922893030641196251719449277353298143183174800413168462584161148017699476945061696643897666740115889078146875689214204550531477652679362086960203124802713735751751231561198117229658413 (-1476826158303299780613/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1021899155301070887234167609693753610461425928608425287665438686848323513486213387160339561185264039653627995332844253959744178903807089737317431897552109082758408253420302643174244886682033876415142429754939659230329979361202760998433754500759853 (-11739425978135518664439/3100000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 669 48 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2413347744302490015099682006431680252576368975257619876797132452982980014364914684472549149727361347729549768089565324454144335057037622358132917682357088634690328704992882359360705735518669901992792457267823554882163896774093786554964849080160556 (-11818982297916914892279/3100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1848550095519895804768899496491474819888729458258667991975130185608163039672585718597851545243046239494251506775738208945321501201808565779413200603224911300501539103573044103107911048459718460001650542339926477056443969756722739402611370182054189 (-14778022358522513772837/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1045745980526765646347426751863729089567328660562614862743306310268695721889255304971898755048782052658817593038719608078870341690175972218018977424147369950505639582296504859050580807763715903165903397271063091831016423584962555377405566036144429 (-950958853640019750681/250000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 669 48 4 :=
  .split 2 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 669 48 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2451917519349052177780162151485192283917785657234276855167986712966617545337297424440870862351121909623488113263568546522247367859350233615237797246863240918474812357679973638585313013273764024773623666394790756556079333364580383272693160533840172 (-11826328000693157598303/3100000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2438110561963970409038765025683439013297558416594799091055155856173349387030336118996809649987492003350410295080012216015104880394448558991049580442122053616452528356271349682777515248701895450831324814907147054160342819132149022423260705224630574 (-14673180648997016979549/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1602354057333076619958278179698072248552861431926094085765976673100563974178791017836662099717424556098474570625286605807753476331778863006165855380376959355406599681828335738397768348341851410163053066116908203707247290784270274943177999715819822 (-11693753188286875380831/3100000000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 669 48 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1403455469724448937311011182741182393595054577209443237852413575874110204928592676046365954518830892455832989117162019055521717144162696682568197108699892489080555188611620961780736117689373347825375279957101945096852848177783875495567694216401184 (-29552274232673245374909/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 645550534102840268889903974984420648621884350162990054888262126607352595002068113257549686171739035431146576595776937407683716643424974892196696760765447170399174314515896772347302214761384283218956791440387345640842201618079282773840091445776672 (-58647944929500303518727/15500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 669 48 4 :=
  .split 2 false packedTree53 packedTree60

private theorem packedTree61OK : packedTree61.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree50 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 669 48 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3210860529373817367668250689433387811151187205264718607911611779649352878068421591342384516299490870572017490806805407535419845985847736790134842702629979659893464036023153222382811685997523083053091868654634412404506014705848579521765495932129411 (-29273561911343269511127/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3073124017634534683645515047688139383624787272955624216150858433666898720762264562792563213541140947960060401072926130812271287216350299370734713961122729270768601651222245898047468995959098926595802953445350739565180009457256840359107923265736997 (-1893480699428629941627/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1348733992530118494785494889988292128566422961832071284040878577057128715778359741783277544362225108825831299554653131317276186478805154744651867744916774165547490681251618114067726030645780765682058368081726716778201690563653595765043433949094177 (-59089460869150305673317/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2098161954334614720828863697474538892024347202605814401488234684214739273320835092576583497220740019916917816620336386453789506474100381526068834155741401008090336789260610361062044608044773700673972348853322795655003396558766987356319940320067714 (-29478101093953948925199/7750000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 669 48 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2761544242987484437957168028788626154967794193355406884260455527885612102034807824325039977369646576737998224782543775667218035550330077747288636401038062283307542877768838916161963239487654648364433578631678792065084833302685790144843233429573918 (-922748428876690541271/242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910113476460989089848294409826781599551129558258463390943240164695605223569355317021955813249000910093950023364532977738801929922507852591277749473253966238534762899812362573490597375166487472206086542226711554979274661661627249767906772244779296 (-7325927594411642619117/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2152496504363318667949612177488442116556841351875900754973687396082021608483222254743102020223353732744317753931832596441252805810928543189941468561737992006183991480682606759233973689535091258468667745072831868564273077130960161402698167130542359 (-14534117823623967894981/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1867790260462000871718387761168955495951688325327522369702053468690768331103021562601566204961049527359898852077574500602200951363706371904147431349713124090133953235502933827809155281879913556167675878240509984060159103653652817095430623002644759 (-58816686322782515218293/15500000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 669 48 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2605805915564622762037292510262438640358179774255813992949968554566241199245332934027629174872219578002075702001542964448298131032960704558003306082165331592668855647866856474423931856340343019222034203388669460363131994311970068187748749544018196 (-5908732173129626856069/1550000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2484816955575322514659411671319995900421833761641693282680322907569879712683532266713818281392799099478146898794712034923451896566934401459573410652723016925107125898881072617217092817310153263309009078699225639885526477316959314173138668173676834 (-58870976021726352088809/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393483781400803750301059732951734369529082873965889831936244409394661018949364688153081005051300761546961028546619156925304240892154736530245083222398506071384479979949719320307066169907971454043482142463133664041392344013917029352016443081249060 (-59008735448923130595759/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2396711230620974681827549094361161878034907934819704243866422358686289030151596201694986676472758176458037610239888595021159011251077547505378273229993431195425130788410808088197674185188446779846814498688689853655326108525177224192223986124869908 (-58804672850926527179793/15500000000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 2143991191484866655362404418437807364504601939151244585243969932322951772127362240146039488194853637783854519655507285082913900564751594229872168292602016912732813263290612113357702558099194786690980630035676269916021267345077060477451738244964482 (-11714572590935349684483/3100000000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 669 48 4 :=
  .split 1 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 669 48 4 :=
  .leaf (decodeClippedLeaf 16 1957232896263208810216012362420047298086827667450782353065256707777823863064806479497082580088047459002864494058151553633618242288227661735604073840636882326445797613538519603626202420947023703236923799476879275791569724710735878380317357690605847 (-2362681591601867022807/620000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 669 48 4 :=
  .split 0 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 669 48 4 :=
  .split 2 true packedTree66 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 669 48 4 :=
  .split 0 false packedTree39 packedTree72

private theorem packedTree73OK : packedTree73.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 669 48 4 :=
  .split 1 false packedTree30 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree73OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree74 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree74OK

private theorem numeric310Positive0TailsG2S1Grouped4Support16Direct (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (25/8:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^63 * (100000000:ℕ)^43 ≤
            (directSupportUpper j i)^43 * (100000000:ℕ)^63 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^43) (h.1 i).2
        convert H using 1
        rw [show (63:ℕ)=20+43 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (63/20:ℝ)) (m := 63) (n := 43) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG2S1Grouped4Support16Direct (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False := by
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
  apply numeric310Positive0TailsG2S1Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 2 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((3522239/3100000:ℚ):ℝ) ((36981639/15500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG2S1Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
