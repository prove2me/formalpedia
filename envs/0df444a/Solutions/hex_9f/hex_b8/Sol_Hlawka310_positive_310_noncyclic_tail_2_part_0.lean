-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_2_part_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:46:52.93296+00:00
-- url     : https://prove2.me/submissions/fc7552dc-4991-40f0-a695-22a3cb886758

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

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩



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

private def supportWords : Array ℕ := #[409241919058683317900047523121949733285982777947483926276843413290453198975315790461700345081404947075665006973611510039522159483653308869846165190522339644754838344176926201266011258601341473660094095389356958707302414824538257959999047444607239872461224374824079919582904005142441018412344643851834005928960666786017432668221731211582737437788945869674957965190722992256493524111116222342411528318695455928667940,
  990930269581705765711382281743795795942697233016086267651408227468676765121196566136104115415026729760480628782793318901713683923245969515107425381414063438836782879609912903745816337828899270351006378759123885683176869783367336848311368873552513889679991216479481546187814437019074081549844364718546949301997961396034220521528186744818478792256286848478172133324901185974494965141835274564381876006551412172634023,
  923747517806898314723444152752800933890770426304430113027972529950753818054310238219581241376064359658471804712488248330543340531578324607433112510321943050202698686573832172257629030353070865388952891672001317175774473172484771393063500224540136266426401915538288861210870321517503896012503248420317742676066762389189727714695828807580754315666910267358262196300314378933403969747560052899177544593205622592542344,
  966869073782075782055534679636091021542112766626033298548787974331106547691785079190577816903944099499028639763827681059365412025620083963238865915830986564628658521239621907754240437118322975365720935794592927092061657975149607391709865471425496863710877960798277876721516426766636282283460017067733517344231257032518698065920480970568137198599202705067987144544860298298861646246130075346975852749060622369895363,
  448929009613201843699201725647368434833149400649399273136018490994347879147896353008124911549471445594361732672043822138769006566346819353687000891360015871047438982974252820413556775138825069085415460576542602210114120601346083945853382421507627922791677744216865272168302334121223865170006048833814914617477290015513955427647425116916153306371933780667495506130775026358591578351184850064484438968797703111329906,
  1003564811342187636125652467955159309491921863970696558311168899315651002610452296386298188162702143025738935901885784311870527629059607813059294768661790919793116543839010338825971868001140442723430378619862733466229086706594365237810470129020394583249034571720531262771061996005604260495613292337542716130942683728697293013513371547441815383988502831328156794429863496882577888081460723122692748640487745659315527,
  900171680548986673717933633535830425519559259136251309897500803268068868422340644506468265557194719573818421046123717608470611876054855958613233604019263253945331152086261748580735544653129985661143301023749143965108096043029680208734353640197899682305497927511809230493866003032187298517656541506453474001477673689944261885057307300269520747845221485534008039653891114557803129475553859067383905510113712240399930,
  932248565167478540230994237860444249173950498176800136769876009518254947305178243968427797097934847660795479786904806721681288878973014042440363564717607807669527075164871819169609171812275587972960970267782473427259318381775927528838043751768027566263616330842663495961260605565699218614157239762741757637656155304313774819134080562826835193529508819674977249188905735571635529855657698412574640110075112681940581,
  957306454856926291312478620998699673197547489860365015525916178382886696346056358925589309655136569280273350433051188881472607008720997255158206681921859984294612512674260393993719279006749263746042449275368882599841975353461896216729694095432162362643223171667781570762618295866433128453911017352897566159241337575920261862518307223534000613306610581886996402702338336863122671011775220796404520297352557312645103,
  918252744988982954639300128417158379152778547040970136192807258576647934004224476756013196341050065712231317291950369952591722262863699430178021557600009285426699395839202947672505694131945990734702219802409053864129806153806674664362473499345128351860101631932997429417638784449705578559677010954873272309222983991592259172076183780659590826326888631331691971720947119640693217494133221685565708620237350206470500,
  553790917103234746321654464222761775016404295729826010973467212542913723275799814139380392333857340472917881371911022592680577634969508762089440026407150506179218922073141766586372674257781438700003491565047964132910972168172335216824882572162007639863156409006549142081494557298282971261019764240104214156218134460270922066261482933149550340878428843980771859151897075051716446161718344486868755394819960406295649,
  561381303998808471558329939285658553478646612766735646420722692549657344946188123958693358022742673644924751178911208494511813499744798176735718172236585029952882356276806053187989940849382658824008644451537008475509462953816902056523857220662097945029486565137190380927077830666079250070142103809532821930967387177669711235082480002243250259500641847347792977675244279464730354045101434378296885572519045167824599,
  957209127242227510908351619240918360329885045975331660791798467526564965798682023149734098800716803717654019635728197506853535579778427618152613259191561159152939658390006639782715982764863046498867342212976709977272296377931874598006034187699684609321994022372206427541870838621904763747667152025625137487122266413724022817544840796443230434844552307402738342784098462766203016028957999736017682442937559027859351,
  481398148434895935070140354345100068523396430018344472282198613015161516249214694837574478596830438529853697349965575445849107329009256805818754400632884259474817863515106003812219570963657206984295835824590638846094395700793218469884994356236125218512438900821837041331086901143374456455601942569644352300496801994169532092117086560059972515957655384967815506242305496186083296245801377590498238544586301065004317,
  984465452189771933705435388445781720286747311834892960966310112398912429308357746632900876488690388595948650795339934283625522575762618879305685118291255162008419095830659446464161426280414821904780101910489944751093431749281529492175023292495526918056219002967991410622565304749367880532349308164927899326899748322194312714767495061433252058419903674936354175828786301793276337205566413842136688931216102192721739,
  972803670372466591069316991677974090511100556126844089529546251419822466437836726140866766968584968685871902336769268610658377400162369101414279520334517835421015560832039717958840668867374720184677651747974319224684355274638186794680077005650688272327980711189582943745824513949201400330515474290582726866525304789746686784610980788588785289316003056471234562333887925486299843965537760743761910946199099288147185,
  823568204761798462224435102901225545320356492948461096929112181702357046019127516368409856913433484062627368032611381265723312421281654803283226182198666048136963437633970130476563516394533980099274998416560429046388155462073815058236881491232718153076985854596937756262600844015530214642483261152821109328866799078712770763358775931994107680926954586791540374583180325022295969533338275196597894489662105288961300,
  890430553098801297338640325298556743239755395161030975656436405199302287542277907688814369731891676831420639699247326061868882777569300762511132870290388150103565903473251601758878615636542248391963007634101348169383448070060850889650956883382054938028425471973149891073213081957335098644712629238298434799266673861908761880087206546062868517901407739294936033321455078596114400596127257814516952729105461311094203,
  542954333718375708629603226814645121484429960923112788984210318263814144938965265473303550263609313439772955485447482755340150426330212696851663436370347992621828554850987952601315690191201040330938854142495388125614194577038848952959269497526228817746381623613738412362962471081918306949789129786300999517384889605624057006881526826206317552691950487188372040467783861235810487256450953727838501348623121224583102,
  1040170777438087086482757444635559855582818185526417669016711009878698194902552949427981791837193188229998284857162330824401151224987223172999446449670662046357382761728904622819171246958357939157603018948585047283336598805510132709942179834625986954900440786699877598637711526997229681764522730221154153661650940687729846301612530679123560602223271712509758075378609930624619546648764191712522717029186526610143693,
  839162159525393688163862940172056638249303822150877810191593105640746307691597458825073762859164151990508560051215095887333177195100531376555364757215602065273375766502311464855782121832888938014121346815176991352627066849628322732654803804138419637007159634788128223327576678861929533307233426374101634384875337035687065393856686558035759973160131952077416456606340664432332023002704071297019573533215410870238939,
  1112152787545759694527877287283659281238573117981979842631717751364074328171617144010350492237806883585552249012533205667647472870099331315148785373271455635450245129673193284815946870172799996011656634563460094436870416238930072141347432496975437713330249532071247513442081334020360646104124948956764423711065661816117088966685305187983692827278305652406235381912585295052828140017397181852893798937769809776739427,
  862390777396145003156717200445502899818707906916371829539510180696184857211891887181710081489605364103271568234028139966130381890516938531653832217498088656680647528701807201090389556524018265631511014933941457540999832871048854821396233172292395069193219156982175701219249429193244054441379252513556848644027292022554947809795079840359068538584491806985636989999702153489115666080267980498342875732486516179636549,
  629232325568287847331369948257702143046528015311419465461748864682235032969368202254761136348266755465689313278777901535902249103621019049935707347519857278416002360656508900037184008097712604766267248465460119398599745871726526792750649011722290372074216586412519204591440399081592254557685612418640564965749856660971154239818879026695765223136677107841071286745481204437563945104974974634853030095736219213994438,
  963069990483315284459509485815975514349067725574241644732227849247595351930520503971173282867842515598952631870885715217856764536840840796683469694118478433158602229694510910302272768315318980280837514994809216207051000839647545435824363281674774141363089398672004778516853983805867120539931714762189403967226378899328618255854321790822654692133669384544345893619525902540048385298875437263389728461583251849150482,
  817111042064772248324157882840462087446261472535318925411032568519208638766125000907020254788050838061890642184878713310051463598534178658993419178746283362511615745178023824665976983709662109461410977601615499205570846819854777876108143605402001884953490888826619547716282603329621022302285323418843760317403772441094645974932152283525163418054116885539958686206795969296964231439625010771586511976780507277218181,
  701807269078714744855110541126591096320786196999128267658827354139416068135012126696608732775459446585567890041665395049184534713590290435537186170384202456131395495032577159677365217112940791617380230478459732391620336728256095357228392742397326580182289593701753584056883559233157548473844496956400638651657267644693591318738321277026583188627254987726796248108504925812943875776842281329330402090029580804835647,
  699961149614178485053442587604436669436682947106209300546327857315011887618405546101612053023860195753079468539855165393934340018599995278500875496916472461062972528532278340249596010006377887426807617025298028480424261126285923265249215911989717310193860237210327256893450354171698394391212237934430685189852890503577602759462871055483184709520257231641162128976100306224549057896384524027744172800675903684508352,
  1185992270101522171019041112345970149254568267280347170237336111973783097745579489265256808572003584530116115985991377030341750667756174679620417620002152214606011093765468072759906530188913075757439391493971514352159638945236596503982483541629933508598029809670363996226884413993322892726017152145877207614001363853087860995288292317353735323606484442387875874054384931255222554462626066807098729312290690130069973,
  598349996455320961205562799178565212921472311184815221351178023029841105519431964488341969670961402996386467378191861316243076768761010103933169175986358311023899127015759702015195697251879625588884225822040182096211690461770567572401117471154187362602413565837639698703067015403611838234639021105452480640834509892218693540736836545368616924641108442615347187614877550959358057492420418805483752784681770849188368,
  1179103359580842426449664455962392953570413516032930865271226090086316705620138800419864619234314923416067092244063058479961756153887066728580472443335523653340088646315599413839343982143930589397739071163908901272932699737038874142295755474225268652088042233207578535077451998556207563451545150793714386811596550380281208973278446078109628465536439351554863233880596449947009834536620653229756888269982510842146758,
  819764986129764939473632559338063240954281228496374599284031127094158396007628274026033662732856492811705105902587455053981328540438978592890907657460177063398535299711328378962139074775059168556614352363615217419304554549977081768586731576262848058770310673023895905193838714337350315221981420833335795222209608022417691808136014041462923229791114325469187918738826179071794848766073392613723158731166712390384256,
  1121231124870320277218652287416916314291052211037613440491920053771286458443559910028451089629261305471432099542268374829063711513658378968253958040506849263914012688169787806707002741765834515043170409591201639815378477019185245102371115752573183119297925161448594924849011290878253269942407945956623603460877329175014979996143295256375702566330476396851092629734681740179641405243557065116447058678514437179330183,
  1114121413601680278382251018372486708993366069316364916967194854593597283236077577481317717342142631686668038792193041650838335741028375077548441648827691000510047580181289322802296810914358984971519641956034475787820121465291262705571725897208475517953597808476158751726069041278204241742637031198168889976559307661186827493800748057419359706090641087216616313306354061036030356164434154900023292005587902297993283,
  1058249715413986620333768678715386731884193708386357769091223051991869752297614761466840761879980408115616048634701684183456255488317370577786700299582092127653681782700620210532597086074893827574146434747878391881130139169120516228332232349841545767746944408039640692772974095717092583724418588185139527691782018413615585315264993095300529953024406781749090274397764534658094930389083082618717721813050381799840947,
  694649765375610899116959436723478664209983805923721001064085247473157344938063313232927280705202031100811341510061864225281142922502766870599274922743374482400976242413388820642124262987261731275840324565278694645888142653301481259997696450794634397759712030241331513567165729221468394547146890147816443379578969032991401152749643902901894586806162539547201507830879360715115724340625924352581166780864808867742348,
  707770143085345617929972446042660300673096327360403671037780366844877816222616382503028660031124081710143402852318506824479339593944428285804836324220277751049462981685053308825956234817920561495079993582753358294610703270371151259946361387996969248415339238667903378245947684485939051065780723840754671586437189484460338053058869698066660567721773585912862281806361135898795844873763413289443962535411597347383609,
  1043224740653772118282347769605465967553766813463195005221511570016969586525013971902624469974883565364882802688509522771518582463214372898236928775556256280316134679346838986509954863763109643436378714379072660860957049235405049505476877210470065467379288439113954713462536911169136864547641980514196308281471166238593441489603272105569393044603258977173119102489585380539956866664191538546201723327796145783114428,
  1041923541604175741338540053271460731338970326377465934802911196005280224603069118868844112996134947707957346081171694376709696270636654086515631334877262949055216482079421153164138162943849642366640956931893592317920393350983092086506058773647511178982001683225144097554680063844881985413606157579109371848679264667928050823639943361084195188010295323332363975275233601868252684956650246889287444147999569231445035,
  613729625047983326667710573772577517517419589479496783144462007193324965275241981297268994605732607855802234215586890496480988086652975565689892592864536931797038327127078676674474842846048665765443126524841303918870248641559861808907222835662783861280703894115272523650591330461745734738080924723008213461981903198344632823463718033441200710366278469655870454338927789757169416208135699674656163419051874613366736,
  826463759333960981578473380820835137810285316259777709229385620969913959094725914535196405391990494038810932345136338655609762365063460463519917891978799574811801695955577821079130836694248100343766772104106234824474257274766632709469685161016589352854157407040313874534725903233100755276060915784238185297141867864772344567239838589632147585484004103729638919228995479136481986274507788780818427962777199748574608,
  1093122359698379879547636861346361795786574371867267176267483067707051380528314352146123736198059684070886100553808522908639869958663283549876008292390957597012941106080375783676752172181792852428511953454579198506701975371442488729809180463630772532668704328862402276080486672409227930064104397816273860967049247244930336419199435549430988667722592962406750938054342000082525555496373731455663168581452133957279694,
  917716437861011748834619605066117944660228244343793127565236375336596681347438140022595062124689024585964880546718384295751974406715419948364625549164863787432794106589566032501990800903270465940862697658009012568864895911582169415754839740156940135357075588957681571730036610186686426823018116298281136862070542771363788818259622767802756170420571868930871914625352427760924881818843755827052047036151491784825917,
  1145905632753328058098300160775320800243254435262814229498773895370156063028628665094096724672746185111532912934792267523660261811959213662954265949350467525786746936102192874108519791906508882726240785036439182306664619911765475769642805190827400447419131231264534970131514875483177582065992039286404954155026489898757323443460490430867446869723271432851523430649463733439444462816015941306738038826340596540399612,
  1018661402755969683295183085360055325315496897264866448436145078437238513877292086744250441855192463767306790501008119699670916718224086333740302320998676566050085059980973464964958707732239137095848373499049579153179805857266362407063370599962786294803162708791423356964415575978180370132520323912551498804019468776072465796869706615876574636045185124430813592321866344501573639788733464682053066104888720199111439,
  908562241370617422454876156354272996369001292574950895503001558135918917767486355448237141618189739315374633584924137706293026104903594518417497080621134734922029295279773685474346666754067529270779769478132561451687940797073296987541213070892839112263180295530682452834243647749018437137428879179413924980939202263694903236287011977839643700324962242251794934494845785585348008097823776132859519736967853803885729,
  1176733589378775945239447022822148140359731033103451943508886572884776829616849747206004849680904733106974001936532481026877377241987412635449831235685257579519997081894944686095479758713432264875129006415314613779550055344470864983207740337096401825007809568108077359696664840188873671958447575983560559708118728280994631385369734524025837282734290623382354792474667886876291689206077851351671693275848290500136191,
  943617244839873294515491696352888902434700280223333253972280201409442593500110758209154292741041054886177604152154799267658484864674408495794976146268232009209138392984466035161025540993706258050898147728279738751092208966672986011355370452513324376279889144535400111232257467875985137049687502376482755623685957745525303657890628456801376177270118270367413338209833541666835040901684513163308577714656664085604115,
  891224407023149986754472813303503944787161935716222137880254004100190145381414354566722686090039702144351148650484263234836967672709617787780999329506436765122663840674583926940143629664431074698324650138083389983916534784084614824848252909189723883304986662477221598316289743063741541869653000634540104318601320070433200792700437690325840544905297183497851944286950056893571381255452829380455276782720176465603870,
  6470489447849448226627955282020392357239423209604084520308855310718759254584344266144312676655416533008154382402767493921669499397006535752999861867233373221605925560609176570575187]

private def model : ClippedChartReplay 64 791 48 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10086960556369/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 791 48 4 :=
  .split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268504368081082490862760248876148602709590730386459848321561168366195981486590330554125546321517335262195871974595556535253450313407311965459284942537124405089678998202944534399992317469700659279479854673157245899406325667639919932864914280841472 (-94113901977353908653/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267991764471555444903670542182228086573305998313827587229641583905885607302038589153740567090415162211613467588967318114853007099594248832805738587619082779859154341816511849160159757656178543351594006793423657317808807441390733753243454811308292 (-23524785103691085387/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268821385282889832452740175650402019251001964133771451848624456249512168843899839698872396841306511794787092748094265154184570853837942280403570442261603647124218187438949052853902981714789451514454248485413294325398566119509641920311339320770819 (-941230320568022031/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259430033939737458163104692862572707930031217768493152074322788844145325072250325657305758431995795141983993665431943990261904469104863417158970125694455357596509679379818861417294860645190902664262776519232627074580671747247534704697440213164162 (-1877052274417260141/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267765338497082793670927022468391277685921426579634293917818448995691782323856758202638761748018522389883855091860787744745658897253580843482393186733090279749340884242056506131550382447017886088137095549130590263051998613879527509138205035327616 (-94092621368635951209/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268248509074152106501765506930765562862874461650788730601232784855035289921367626130360204112626385182319529583660252347556557874126825213077800485309618541051364619162976112514289850954503295096537157830785396170366769569511660873464532696989956 (-58816583381385411/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266937020032316777902681658685112858969596562449535838308474128297592807293742556224015757162201117001341194510048926258063133268300621939773279314263973892175886102502733197033858169936036404645602544660863608686438884706510600324380587942904067 (-940687700458151931/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265044658373810508033874394590844986704392618307815220359183453566524926453997600915349075642425722979155598564639876809677542512542608543896891424381563519020577540699034725613428578572818663850599973710748681098664392219846542960100429837467778 (-117517854718338987/31250000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3258932876160517393691286493931224723524770093203832993854081864263231542426969804377816431007127583113023405400830417136426588900895292781091708927021738255364049365671249073831510680233106903193084980083218101451963912637212735280794794448552200 (-1876765964482965789/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258932876160517393691286493931224723524770093203832993854081864263231542426969804377816431007127583113023405400830417136426588900895292781091708927021738255364049365671249236079406943021168923893503345036948200090692737781440290392823946060661000 (-1876765973020649613/500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3255027633692016783765360865193287406118161793167574206516254664838238120797598377999755965886395645830462349771142839559787676871920098262597060023055328843192844164818824007651337316242166599853018218967020732682997447673641698252743634366443648 (-23431462725265401/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255027633692016783765360865193287406118161793167574206516254664838238120797598377999755965886395645830462349771142839559787676871920098262597060023055328843192844164818824167178268946711383662067428717404016554287043825675270165329542888725360768 (-234314627349498807/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250539539040061170562483321711923822713538440391480650171926126755808438217612835095345517509836564759442017404036413394187711370700650754717611412322239484508881792564067804850345170826086900213516428826240498294513656620396236196148605999808775 (-935966173435643727/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250539539040061170562483321711923822713538440391480650171926126755808438217612835095345517509836564759442017404036413394187711370700650754717611412322239484508881792564067804850345170826122896439745158781223336114333013349938023355086800332685575 (-1871932339264311609/500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268707612286628678514113957989119420182175160688922976005713111957407925966552706480592449880313027454585667551257821912136274919263992478989041719337997779924482338502272159491490571741978807151711376892036710401743673995584680739938113447641218 (-1882395096236185119/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264156874764708032639288765861741878422697924175581270242361013920687307989799975902025148995419629240473952733236220351516041256778545846746520214753769615691744762246500264441240204844057278226071024062765021902562248057170045598643198731481216 (-1879774413677539287/500000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262920192509791378339615834070950974003994887978370131747338561022655960192986138757488603414944193419166701584516000342078031435182755031629213396367206397900352381329635146806871711021748928820414245344090327939379351840485972858667213864730888 (-939531105344884437/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256468966686773663385156773876181167729875919660927824712939312102458052830503919158884054123407899954512545677775486921326529844050768687824512048615137178759812002784962159113146590610512588345826343064496265360997469513091548975965658188837132 (-1875347028623260119/500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258111303850978559959120927234838995660886174200710197635659486073680091829836560531674087811893448334118931827452082282223737755414927769663925051634475200127480705886487960987023718368922346417612749546626415458674413755144792186256908315689224 (-938146415214256839/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249970074979334500434493829544026545058260226123991645951021752624625347764120070096450754552875812754851161340004792434329701360494981253536361170383968448541751481481756750122857339809719527598413353330982081778824577335489919681412267348230408 (-935802201837088529001/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269000952827812371209055406383280474871387705113299025507480630157942315626340347592884518724937590400195730953404005974957975169475234288062929701772273797114036454129307280710274748186342841276178704139968088781845642387162692153736224881365260 (-941282009626508907531/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3265963151315008660341509364626867475306531546997455640450397675604292122458686414367062285259585737851103748450497688417265765636594219556267716125326535100893871659776615547512327083418078148564875042788247355682731556498522664462077395924996226 (-376162917306376173/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3221423159127195361318975508613749357164875153846355550422728580113265440138543635009155600477464975248366239238343000895828329014135364547800871535082065943602732156159612660743665649060715455858399324242517523609766503828181012786624189624152194 (-46379118856678803/12500000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267734056132496789181019807129382443323836396642140356186895065918602755869765913129260638541659701449260860686007180028645572087576882833460955286535219707588164923453740762311473032065020553071641099609990355607628917212190648063235001366737026 (-1881834399797799921/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251931669381444764316590156889214843552514455865935694863237132172436508893800771999436919191269599824490256105081995358318521012502384159256874264864829746214765242152519343377681490600908948087540866062687007125504335105854036731258247427895425 (-936367065615023649/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259939251448185537271467340523011096857246937028821067062747252638849678901141194840204779430089055907229180335920963552800898583137220012601935476800350364361665660579576513918502974879748947344648587267768352756921247594519135730838446424420481 (-1877345502689526171/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245852602113962563634861545584509003009967898875018641881378586143105520598577095989095915871768840348570403058318284086525545904888136840953213740187695225718022657228999425317118782357695725186560462960858669749703383481515414835987786449166465 (-46730832203366302983/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268607019037645276764299074260407177298642571725880886144780560480262106150553439513232228526905953676492026463477018814444496853139691364496829725054306179727102493282210183497800309527462002624022224382216019304704958087308667719165272829644930 (-94116856147046480901/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3232993596749467616075285948200424548212192127380690375410467981787184718042803520732834448280217760228939841547460423986460533804682082685315162462556499139648696043885058532635513234949759574722405875876967590723832574634627807694306922679140624 (-465456990381269733/125000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269801895967699608826792369981747354836761577419044631275379006443336341914565911637608934319368723446065054644020772892770284574274925859895094590265976161156134294616547296019823550342966793484341977343448765808859520798730342571295612715565326 (-1883025213762309309/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253042727286322690136002129704710176032672252130845515649996203564466096420512387149609205059815226030113039415244704781373060911122046076986120785152385736958476630481605358690962509562637603323995109001623978444658967677011497927431011673473294 (-1873373933453390949/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251791979688462085692150997603144396456528734456183771619754175372496975851201495253179722135352785811999534378439409036960740313342960174628779090383802172821548339375924655069438528983183310369979025958786358800307043308755086912362475088150798 (-234081712145797947/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225030450747657791223073439972506153683133573421509564861328860794398959919846127305230845584189315776467624390786697858434636460253627113442776732531975188196064891738027920816041086842689860506949978567931699129832613960806057382083217427955842 (-1857242159041258359/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3233975071170738250370945350566911135866001689033416859077173141264975787166214765652230974036971492941479986172647334054176982135613930919727709483943247819920047613901111577997186194078006402733868769568700205438619881858612037065749761890353424 (-1862393160731119479/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269641837574379278217032299101756954333235618383671020321430428218997989617522803598004565440433446358396322677007481138702024152627572180538703573199701113710581561811904873907910267264797256745711490267353332181056465780512919014986929472962830 (-1882933112963821473/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3244580548126233696073177745928601827113192773138716144436796477761627013626473560639716286993651787081573431708543956245150729868828137576109729198348328126185700667420671289406616413121566218845913964169544261784402411326437182637604325577097486 (-23356258330017069489/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259707616087437565822509196403486518604616718639438777746289133818112817929528267519874513724865964029674027198711881168041771937705359648418831328152748278570534520818170710448935944108217780315065436574885143172286139503796294959268938009968910 (-46930303608903837621/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257153714465781997700751831257775473756094644313840115518668877198643824054335997845874469091538064377990789828015153206325297540489285289532904856934907212564690600920294539745443232085848121229031421345444944058622317390672742808864675342749826 (-937870678079345889/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3026359487272345759319402954361781827174807121054099901295441758380159914042401144284124671931408115761306546397533182713464534711942184352196412903271201227731814411578569247999941825442092453793984028543544873310379198417819289724516508058419472 (-941101748393607873/250000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3259832979968161584198209965149473344409448758414449523864467019859203251100575272857312381588001714449388653854860423335033489845877316547495118833110119698423347171613971399193316507592145372179445665572729494526254118604566558785742105539936528 (-58665134375166117/15625000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2750377715130097350841752438853624081513064358893850948482861658093151843859320992682907030808809545589283250332132007854159980504843693976133657318001435136058961854023535668865182202624768560353755389630325636755073976926599953753100982029287694 (-1878111148281706761/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2372145978934000030242288905411978573787961325990609917493827053099403751640420641253408091646329145145396641388096649678422345135444818763788038151563366288132694377643622955207003275630569590876293522686649149573125822694329517190942241671328014 (-1860765925527411554547/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2151101873516523586396176441920205358992184700223175742100963312044776696161776651867064014393964406767390180357175405335689974005044829265697178216360332643159668625933680474977237446225348959932174314973682655835386954672761354016057325821583490 (-922184552135212287/250000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269670176635718938783520142272949804921203691381511526745335445991164951304224895174481215131872981715505625708642402657627397603103912701194246215455602613656802787758128444915857693519853538440796648480780106470437968638949592200836443194581120 (-376589890108724253/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259157530943656602045345970440444499880437882055210930585239357456580202596485751166662282262159774689124201787741793141849742876278935658630060445460923749012986094083346194957615730493821817081964143261157750935207676759954384697326210878013569 (-9384476718174887673/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3222859152501019773499575496656043005739363699399899424921533913006681986553999143381887908501927045486206377354344276387485865254533458363040349376154863930019006912196293180527497356718499128390110553262091879787986689011491759254732041082642707 (-5799974022005058927/1562500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3232820697218977247677152387531487002094477031496369323800954629324999773713303388956728911388846862714681622220588697739013610308434682134163846369291161880209323812508231567512684259948522805931476848561569683304798080886711743292673211452260627 (-1861728401063386743/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3264840841135773935441600623792869852200396910354171764433192918812388640429551267185766190546451701395998734433936312767286110646573117778562008996055167008140349899405418362574907631864714400836207533006879789793159046143617879244280370353307927 (-940084117119999567/250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3251691230157890168605415570830599912796572730127784747934020555720059687822415926294922759441352994459374633245291419422508211052428546310700756815950440298915019939706846756691709873664799668089624123815373071003040618604357440645267106790129939 (-46814890423375017183/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3154694984256934605072932464311282844641134894157598389215050383311253564464942739011508836218875001808624061582952837021608533677425291436941865765028884555314539416093451467743511856425412415765032797470385761688056353646776304238123504543838339 (-1871484263833603299/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3254560586165469845898832295902302470628060830155220882284309751166129982329124579595098437962945559668751322644142001684317385828762332711079375439733573467577389244123548411601479792664565765019844680707893381330465207651343796268420988467196190 (-937124006395327127013/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3240038249810079335835934301887327669922651028857933316279807479106195561652598013344733260362512871806853756308458129279885823318040424905725589676603873992041077889050876159219121651629429890410423754871215124703939309931058086144075162987258143 (-9329424395513558157/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2041555356528701578050550080512632625552046555944018553963690838640682715257163825719722590481398436677100951747419178358187459959997914990032536603198256335114632903093131012620659360385444533621087146500813767698887700049014002601173827667128449 (-29377955458792460979/7812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2584031931184955613062569165683816787258312442875248381454423943271092381042094209866162685540561162272611333186527145112950599124923864364586182976700002524609230706463379367303764755298902761325666657729560674365852485216165246778579537824538753 (-468800574101803671681/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2236170005333517639895040231259838945403572102346042345102143020195054615896947027513044694224000553370458344947265955240806466722030051709042241508733653676834358729343863874658660875453063637742517654678161162863705737856718692947893894183252258 (-188106287778022274673/50000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2560183126392476575753470124749379690220053550030020595513677338390295917959615837769825596822568632076307203060284023997113342719806410818598609394865708914917324907705244196043043194661995267921798889657012608772668070610960681469507100225732887 (-1876645923966178881/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2849585996678366463416399944138130797049879811731546796140147583362628701947589289838737827896872464113956283237064402984384212098685068192084871455538417267994784960635959410663314472747765236663310751480783356625350999359147592814794863834775680 (-1874735399614869891/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2601273567176255454941823666835537960438803063853531814427798529787671017670318619766205951665652066727239709496387131533200693322390780284443945989500763551493594443644436395095069124390662604531715247950544295700781215078317292885787569443000449 (-1882949565544565733/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2434424035578254752739337276375591044474140105067114145109258088364366436824836599473925599786031959198051772214180534522868004197683971000444222028543055097808872789138757455507482196285811314855636781394940579432648325189254096750897127411843351 (-1872903396922300557/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2151392661458431858319071206898677153804734741810081308444026554840209465463304802461778145952090371181524802531756872443373654998659332127182758858416273270151977169914604549563674745702931065713273011110180923888654566208889032059089814254264450 (-923271911821455687/250000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269810439361191518662390825345308247497146045931567420737847310836509979463986973456413859809405513825301044652442839461370790600404589772433472050634462245675539311738373667554977996930947508385595736887397793987193619054221009438270472868233489 (-1883030197968349851/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256741287354335231313745796334729929272197602818592557835699605182070665091356120878094843363778628082785409105945405566610263100972599804955485288405898319002452120221773735782470840946729955192896395471308108610002541391898998982591650232959269 (-2344379827517680641/625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3260710683414820774858179627964144076899331919519829277520555815445981205478567151458692996772031700232806714230909413648485834932062067744599794305613749096623382538258431648010820939814168154481226718164027424516960842741636905048803568627892353 (-46944744041388237903/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2614736679020210235805681151227472940114954698560065916874446520163794715146342816041029907456567337439828992766799825255678478165371062861369128296168535925251551386655699373906630716889142008930494159873640836627835327086984941293937860286554390 (-1882149346215073387263/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2742012508695529802762797961926109859359728560283807625807466383679744691932153171071678993391214636770735481923881976052360812894785017368223164554420979814254215611495004073888910264770622180621460399082540379706869761655722377546422439622115606 (-936873192071466929589/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2809583744593716394397575077996580689562731867154567070558640967318274777284641230562042810104439020771881096332206150162090681570914629085578291723147643835754245380016473894420339165708950678207857985432944742434934305807108679518921549153923202 (-46988252676787796181/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577397647528211209081242989101705254530023424045630451559272921768331253506164294389338118245234652074734255468395977437866798736675725057749796938442811760703828497822988597917903774720442380379834902457153408769939909307352092597064800225530138 (-187046973626088548217/50000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214310445434890863494999436784203288945707118495735579490503982494595301410762150191716485017179614461976243387646042430576127672067849932459604491616980081148247161750545641850232429815743589869424714320621185693348692795590142415523682753347870 (-470749929133450929/125000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255783463546756592247710728990839344859724702038358698888659174995462939353759173556548924715576454522148902947850480381500743054149717672111824855849723305244657084438925466366153832610978546419563201942686337168352931250344434003831014089769089 (-937476138166957135563/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1126894778485383449489608399128403471137523778521716672684873948775300541350285366521924460514040483569226399765961162192982522909676050063443554723896634271732739340322080539558288505713846973242135821375373285107941333135188346140393574822428962 (-1882025956405862727603/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3055289240921885371048648417747763006115329041656048950988934226345246511466633629265086140089520502882774337081278423053234187450615345076456452258506549640873825154863682360706222695092292874021866999128258092175759193780097896452978135597781121 (-938696550715751479377/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583500741415805223229572647318083603670751830729920004100005783811004462105000114481394931465131163950104976462125549281889785354761641500374420639693205914438517510071250567509952018209150580171164758051489480461678976787076233259952619516588322 (-941413672584137874237/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1997274843871279838237924309368254678411262491925058954011747859339907096178578316705745693098151650669443513511999943458009415163870567608573310236087772340684647063279323109648581368605742060074201683993805106828264861969429823513274587212152961 (-466181242756885998597/125000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3174594735642334737824187929829682122022990894446297469640287267791642760042652445022899220872662698849996479238700566573613868087403616521135170713750036852953323331426725308246474436158455303105871694274778724931273063779299013573732515048227112 (-1878769469574152751/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2934739145679380059844833290718311249523303931883186449048945535971148782726155251119285734640114742051213903877486643523156807265313632074250526092214518345159123338641260876437888306097091096343375513139518492106508102848099171730394959711764611 (-186062315207406833829/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752363596621633596292689534602454985251572366406970445945126020190768666504015367998776225007568586565945754102393507548479597698796729102642701705644115447542132130581523052820985498225010885643873908733480636702443154366909002911804209048498306 (-9327146709964039203/2500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2908073235023666058904944605136122801455381024836685789670558905995938159043754810611111664860684764192371762155838769062088393090144461922878551974101530131225024564791494357667681383088901849614404444960927526488272188813711654845767648286769433 (-1881729252069325401/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3088463159711021419887429261316151645511488204205355536317683114870014591016993789638671985847272829566374833297955003942683645965429724785434582053868939058518554568957012094551589871554604430576231284836215729888123636687802527061978334563209347 (-1861667302252204716531/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2378201083024613972685134216764408478980448541117864676306061891809736654612437355316234937368709464255858483452963882519982012085955502015403008493503622840408656322186595245212899820836721991706577376777519539387568483225302182952305930630549795 (-46932253378806824709/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2928567976462543914407019385196532370733952365914275006367808314510226073520831810792308892566356000628905099547988500653640740386223925743615525269659434750806104863363167455730450635546934518823697240498073862846606329964067239372286807796252971 (-18769931238406906419/5000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2646040037432404143348714322974226239822545518470142183917102170450523805956139614267895258336728276419230628856657980819270002904293946382893660844691325095491243336261262635028827180796168341463617547614761213781825835875964626905646739478761764 (-58500610270561249899/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1173458955851409217234898988321880802628965706246735186567872646359497822035614091221828742587372114746077978309541721907825255573053756586189836360248362995667461434680176405355748620419370118510896613328907765602562259367534464742933068674384167 (-1875670455026362485717/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2569434840136509281190705368460565774132700488489941940071350424580909874480886072760286886888446450397918249012799827309275808570150314922748621206710945213465629771796464593619602309154703560889617527858339701535783676734488834741901728916766849 (-233851539855285220089/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1254768046625730168984435993656665290220293493694510658001702943977304539446445341515089484799382791631610920779783254205883480618434619244320602466272363622204773645092096771424639156834622680053727311844727061220967722491061287218007398789579047 (-233834413721546020839/62500000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2748515515818127618317113134471326128636534394944209979352966933916337118570399422927749884689629298120515994862948346208529924203035045188864225772285127814881939664844496657783935574883430111934777829763412726315648672504136029373149491183046947 (-58529013849418251/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2240338217621214813568505164521432665187056922370375479431190675500731378209541422054892505006653886443660383611729638382775995914765373399469908919434395460473884480979986645884881437996389841939306196543083353920494900431252667708277269093605505 (-18773321030953921371/5000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2509924374138938928497773202772804440269259943708002976646998700664325230134179460815061153137039382946679863985585860546797089481121873509863818734762013950368331660688636684124225625111141293963472264987480175766983076091145031706672282227081497 (-93895670952731049/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2385467343377393626946341965464269830696859251671169370694391002597238281441017553881153063189900339986357376579767095568863673279920461900395787712445065971259286485305276402413618885797847531274912354387924510127381033170030401907636302588453146 (-94138417400848451667/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2373092654654949165941881855465723334344131961759581826497705238688208346892333549010212118305478563216227252557242754279495069265702620667060862427620794782975009852056244604363278924601554568955771528886667136566798297798475260339898750867505427 (-93965456653378778109/25000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2706161850956357231500840239101672955233463357068665144536256774384572326107800843395258236397825778134829389705440448643958887102387193144450145151825541958362538940539449831419633193334863673011282775874982676139003809831957114072544084645040428 (-1879943895706295294169/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730599666357478621500960629214495393369391101744892961813005802154982277701797175692825705199316355618354644546767374812041867588711679495618779285055603770382229727082544883353745877349963684381626249486190328067385127063853096552345867595247916 (-940957240561320068007/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2557624327947721808878545926880704790453316037256928131436641375751439219716019052773583876019766044390263207342406874784826167755452830235549371703435448312434491134444072693880778052992373069149171511692748701345431737339510610013984757979353389 (-1871520232961099290533/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1207897661534419653291892090402810354933856403902438743902337886106048894776518047342359065900143508704687656099421108588323336479762031714305204569123827129490169520694918281910174539026096483512585528999318426274997373996763791871595624535150893 (-938776382201203116249/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1201759832389748048867735425173406371950350923092181108723086177638807320737184092368833809588210724858576845307891373796869684458599621015051456081095509542451497970984997425406898752637478468081045115833394199621280367495366563617575582719275309 (-1883056856633737492149/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2757554113569621984212357871984965788093362713385877954368890106152648984009281238556560492633302295336990653883629430556501188991086237898139252548910204599054299342298870814693657083322886452197019328452172892283253133557466766740509751695077676 (-934935547900396946313/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2179456224404982326326033880017380597560378611527659638644469977443267677862745809465754532507999545923273325181276816480079109140947077292308590312502389352764198144230982357121752331164845003455524373861875419264443804827473637200414676230557824 (-234279278572603354131/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2281123544650826619313242227288516587475689766168411524043735559111593830566297096668533213363731509501487044033322019218494477856187345343884244473548822108130949460630216389256082785284456462547879228492612158900460676637854276458402431486558508 (-466299146466633333363/125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2408035602882514981256410727285502182699579977221121660754343455628658786926762750652600428832058663206976811840937241748280737878588970968509323878744268220197896806226374825557471818770714633422765201506794825289767479345998477087329151955415327 (-937036221621108729357/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1446103282582275633400676773821967213143017421703654580945357785344824743779743393633801533245890306048491606503417765720365194437315088528341825079834232063560625925908586718749897164639878308403909941620026537826067780607885241259765230925386015 (-1869202517285511052293/500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1843733158359287389501286054455652238380896840844499256264579160875237473413784586312295877567816791177284059578401289498389316081751908186191232287362252596354711269086454737688700636274823697385890620164119052922498381576047223345150806083547421 (-937928517022805096859/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 975380377736437610360703255097785478867846771748399212713682092786054240965730320123708690722788519864152148763404606085513574904323023335213876620728870732082133178224366413149630734604069297370396601768073191752667658486567544870025047085768834 (-1870960534929757535181/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 722298208113375361593333147566233907046724301541623528078388720762957905231923392748400852526317886415149626873291132984523492052133413143660867457021888353014597158192824530363215644813639358076372703229117030602780896778701933861649746790936861 (-1871227508584460864037/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1908823476137540412215877127811595888513097451384023061634881397402010039702197239233409487818955183809116124110510296465403796730073917605556674826739922052806007349625354162890056437870416972109321546082602124334611983457010510997165595248460055 (-1882947024200741901/500000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3091144274545529829468345314021474993706159395967016470158279747730161368902444891735175970250889575943227285746643031400965994725603583955805411533490726056306033087403848167333885504258807274959586495112740108635679322873979164895978618072498452 (-1868192170516358499/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3088363946949401602370613200223063033496316254342508082244945559279723612306139143438612987796848219200855903148873785654929187995127251371611201452409605705750733993115284015256820589238014210090263934248168035534534135277489282324014656878543121 (-46967317192196278857/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1572640473377565650226670270710184783497863662189714820100228523898354135485021980868307112640305772530867581147763739047126429531929714454707488585740358420461240773683487621690899115550636005276606278787972225145082652059396603019516587057676566 (-1873355558469990771471/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1485696623891215955480991846276508373135115137643207089400319887789694612347028212441625688269031506712207612167388988971424630224116469583287454150534958739645097866784461048520911893009319935512914417735133346437354307893897584063090188925960466 (-1868295935813303690391/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2591085518343030953683329832721294428356570711884009369932429912785687799914334284488408773329830380925573164709276722213103605071768336540507125967180871846267009592001409745644798773735016111929847165765637571559996694849473739121412699796861058 (-1875289811214449433/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2876097683453388902740197972475612611913066002974761093118418457439538358815140022388192898380154222320696033835300331015734207326101565148781144046783820081630421766120509228659266630948895852564008602818492016938178339799381839181895852453953822 (-1860422901366129669/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391825086763693874570411999452514084273820429052225761828345728080405767835457610343605421763264268015188814164474351920443215506728860048558547274819574235019617708280628619916976979635140248679792278223822950934809630799392631742254944035438882 (-940919385330232683/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1751650613969011523456020131362909990314387821895605809246926810415071033454962035309505519779848732417351433949935722821605662276981363077608943155212398958743177307941776624225899496581700711851193634839492668278086911010784790293324103495352599 (-456344277898893633/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2150788190321932451898351780420933054951845346140092381158647571444657607850943095390238867072790402630163229274100558837013332911086251355750557722623936041219672634584174489601641012596980859828553568047385592441016702069600206096922682230472983 (-1855676902693874247/500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2125092632047790786576283661822762109709101136439273989766341046581649653577729950469392469954313544122382691451750731303641744802241746529615618216626809827905623457946609316497898592714768558137929585495290769376370832859406259921072145089593619 (-93914929737271640901/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2177985328143109982228733233988293008934956699345958664445453505286462488830643251445447431118979939620705267597116961473295589244089741312577611778996036657534595190562794929665898090168586056718030633035461661243999461459426298609586240570499202 (-1872698725910129799/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1925405577779406289105227883937576175508154317059836132347322317203117510509899954546384438931025985130480773372005271764205488376520644897220115198792322434900510072872946262576366032786020200080874908512818009405585542958853605318809616576839959 (-941066515884112072713/250000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤791) (j : Fin n) :
    Fin 791 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[729735493376133252291808, 368715886989544367849613, 664117214098640052157528, 742499361230801900162746, 356727736581401333215354, 451988468175294360292102, 724104606867883602613015, 489311382760937756828207, 824906568624627254849210, 728705736313278887728413, 678422195754079572708312, 367383307896859263250740, 455447935389828474129009, 547998962755864854217725, 158324539713969231885829, 358952155063456766840722, 483746267480292877576446, 713955921011672629948814, 358926808805140606962127, 677399356232949577765134, 483962620405512093209520, 299411378838657372928845, 622897587454493593183111, 1031694443400961191757838, 674124843034878280247322, 721912087324217665413540, 484310712628191462834185, 358520998449706381846516, 371196073574573119379201, 726961942584503816009989, 726157257378422648658006, 876926599386754670712743, 729484931213550140571111, 738638983762238687044575, 660731930322584168178860, 663609081943546246350334, 438725763437514683714808, 460259238728957428286779, 382755624665178484069246, 476707015225027167089363, 732903721613141790456766, 679459626962159559869542, 475161613969152837454980, 678010476661941905244798, 802433949672962108123070, 269222543667152478597943, 615972455072665414093911, 656829471053622682522380, 488832722844619359175922, 335822694394810997442286, 346191890061648349014564, 490146242768693143352407, 758893004192596939725726, 726715771756617189614747, 242649324406645749007556, 787718109481054484542566, 497758371207989431118224, 718027269290036189345513, 756745489620508407879349, 742198286561707231779881, 692153310523320948992111, 432890214910925476551232, 788089192421675283076792, 795776688645807438765014, 261221394492248055058342, 432100427522822794421686, 810714930423650576866453, 274466012547360259363712, 812820241189272127567533, 812792242826770162763793, 413771841274466397759457, 797688992598698355872382, 803823593795247965759542, 817893599559272789865425, 262461110853415733411062, 826079194141729426018680, 815218115099691341073729, 427780882262843494059775, 822941864534445641247501, 261646247591732253152029, 339066833452406137631015, 863805564006430649350805, 882442085943046347364086, 892783975721020189927436, 865939221530722610017328, 372289148562639772213449, 228850728108255274278432, 878707773139245341080308, 220225272102901894321228, 372419320546017072324130, 882365276367184233820407, 729225739689480150954615, 778313462355399939147306, 523506549434361990001717, 868899981482186206269361, 920536124928374126578036, 211613976352887877755079, 918309437488691413911796, 921721328543699873461071, 518325572079297666934174, 722990219037755961396271, 122576080890367178002783, 912414735116046468584839, 475523234848368266184654, 488997932845106732866862, 811390816354760017501930, 132776249370635195248057, 1016828795869794818973735, 180871684389816631624595, 515689578586197983599983, 135531045313080852501641, 584558714111435878747004, 682187709113830809163408, 1021496546441937423964682, 230226145094772813346039, 206987390226671210819301, 499643038302222264334067, 817961117207371209670165, 854113201182936980759650, 810087524381813249868235, 1071585689112881728272992, 117684270980286607056812, 623916590039828703852544, 585040567870909201593792, 372788004086572567163165, 295451327064084695289102, 697509837186928431173712, 683542379406595763696490, 409855962582245421048968, 393472497386398491496156, 628450109583442122979157, 405880615942930388023327, 536553981806004966059775, 138275358307007259214340, 723991237185282294604041, 713942139159848310528875, 772800625527566748206711, 744615027403025187977353, 685590790929186578062369, 291198721567450014655647, 169811185183777313307993, 807975863388829548899733, 758857534670294052845257, 764232899195580292935199, 881740501632949971667776, 843938019527248220647527, 109043160592704389418886, 1076118828990801833211844, 87934805485045688705663, 653073831476380592859667, 909640656002545942491121, 71190589042018772179463, 139878028972177836134754, 556919421947657894177669, 804867586664012079934280, 808639549752854604736163, 351698512167233030344122, 97980246794526924055047, 213679613611740208286237, 639745523031674362000889, 510316799040085374175728, 746533518869299364811790, 1128464081027988407420908, 270709629518361535174800, 1019083982481703068866013, 320702107643057269744399, 1033934011911413957071351, 130993342662776975065602, 1133967764362494643847035, 1060160669617802199315828, 1100732424069464379320948, 373875963867906098916885, 1029575968476488753973276, 340872271321525612945059, 74618742421192315636613, 59718130808596952057137, 156289033566683438300070, 243877254486778096155035, 1218344417494534836791727, 1158287832914126270715668, 1167673590002565930967509, 49366554210792307073083, 1129423834115968338306795, 67151052770770462036019, 233585629525608109837166, 1132579610815406220048093, 293825435834471472090461, 1092341411320613046008018, 1084337465874571930439405, 352734194402783777335998, 934265443413888055916413, 49047393438360986572472, 280516235771831606955303, 368423708035505322562889, 1388387350292135638365789, 2081873844194200402886, 561271195023346232723167, 152084636038721590511064, 806427106629325602234557, 886383492002438745992861, 176217395002023225281467, 713188044735299695605598, 735703088594830069749631, 609660316459341220338344, 154323181726359128739272, 339060760799648098804419, 617954055438488693008058, 763913960575354177952882, 636370067079228181441554, 674033750479165163918644, 536845162525361514577776, 333096481452752216206520, 565734079195207249666369, 121635227383922007082391, 148612581577248226334205, 729236315992071043238581, 298149325673579033842702, 718906067580323691158056, 362256496295379005807105, 857466874700668766245342, 76254183697560585481095, 608826231672521817152934, 942123192324348818510329, 189751686824370826231652, 347988913028765587780258, 635995403097332797115556, 15091536401307481883958, 343503940095650612152211, 749997603843125938414661, 297709540219691472567038, 57391196278642838817144, 317670176641650646577653, 548840095023719019375178, 568970941867637257504060, 180861398795362465856242, 431344215923812368294069, 35020880638536086335881, 886530602688763816301961, 42952692077542279713277, 854876044209671077338061, 941951371048397578566497, 156985071992594197418403, 171894580736464736935387, 970332088964069765273390, 968307552949655063814978, 30147787430143648275235, 794297567233692079771571, 859415792074231916068071, 60934681797802165606808, 665996301892368110015206, 159030697774421140343258, 44725056364849917785163, 194010948437311930914276, 38341528035245534849297, 936012384069518867032377, 815557079667968127411657, 835654734447858016556011, 338571812542128677028288, 34270111262661483628519, 1058467064398353147978798, 753794005370688067291444, 826524292840749910237222, 241603025729730107018164, 22104159991474431277948, 884989686912667237673799, 835975787060016807614040, 192890091441539068166, 1350737866841426965149522, 4880863957089833000206, 944146371317302824059062, 866037729116031432360269, 369443968939137804594969, 493042994091048867282699, 60000237344340052333828, 595609976180624190993544, 772780622528902705411212, 285854135478470353587871, 703067159343961256927112, 81840751076365057780811, 181768654781678357897121, 350366792419158323383927, 208107253537129323301318, 622859412152998797081123, 55446774036283463621892, 1028021126766197222280358, 520702480478715539973724, 1002451760058221232605211, 555494803880056265863556, 8481687197035845564466, 430530021189368892094278, 1180199739110949997694844, 536078902726228654658909, 412132223268393466608119, 415838196737817628814104, 436408766325753849489618, 424172017701689392895663, 439255855570910654185785, 812485119697842330623059, 124018273934551766369489, 65800079764844755015997, 76070466362665666652699, 566409999431805070790262, 530787356142144742874591, 76067798385820197094517, 281485191595498935779065, 47004900441593470087322, 350771900761654497743361, 721575944657221033492232, 633301764416529033947787, 46708367649520150452802, 53545498336627030517660, 874025799317293291147047, 506288567386962964526169, 997807788100547568307472, 66137657395479892869129, 1008074990827148825763534, 1054496055671196604269219, 91755158431486248054784, 325030177672634392305377, 1050636691097223362957092, 329408487245098641083748, 1037822293012902485241084, 1046780200704037494428847, 1251888394743578519581516, 250087723333505180975860, 1128388149701572108745412, 58661700397707350678050, 1141101306831101432017510, 1119688398374549391191714, 1192442036241675943752513, 822530716762739973784728, 994691675140135103276195, 47304774766349999242632, 1053592656092565878313390, 253117294174941285192755, 410644794181624351070724, 347994645025411519356630, 1074952900803345733605640, 1333137459665962544858112, 29376629208707813561944, 1097914160759689377307569, 605691787776227144469631, 715455804992331078407700, 423702369183941126475602, 6616916723292390197530, 1486961037002670080674055, 1257219107392758798240786, 7717990654134532984522, 1033569471136138495743795, 1270849540002131622403411, 227462081654519032784, 1321931261843132838960693, 946982341999290874045674, 1028885368829773513889112, 128988610930915711502347, 578061566070556598290016, 14901592941591024547418, 219077176510977067568321, 568286187306249396210900, 726733773958106165511353, 60767402747160162436791, 689992598065763468706680, 540285751458382759781225, 215917740271377965091329, 749420650064039857490245, 74769617597568082000240, 56767397034363258881353, 474539252504447054768914, 4281326575844812089, 717168001664245479904054, 761174313066188028098687, 843253028350448455337697, 826907386919164077013489, 1048518391536362293233240, 474569642796739105892885, 3506707991169291610, 4937110083704010624007, 313496710035343433025981, 998780084761567065801285, 1033094523276393025896450, 1123095569517858819993567, 453964558922428445607633, 42266330070935221188366, 7557646676389178914973, 3002302042383034029, 1098741976357253345126206, 446704288188100995888893, 1073194298944071068878744, 1042033388400110469886315, 430946264928849714292348, 223066903309419469351, 420116549155274823699338, 1214753733807306679901475, 149207816918460850733, 477185424354401410350293, 715814634813149172518079, 810695562997381210772302, 14891613387137052281, 1037624238113833143534481, 783195978183074413449339, 925186091258862130362653, 506144794461813578238295, 481540229734454324346727, 837095502641596682896763, 53589604207431154099203, 438435971611076114424890, 6379468957851475267665, 452382354499648139989606, 626866740933799691503712, 564829296212291700427868, 993065047411692328230446, 582988260082370107046412, 311144625279731570586358, 969552456403729570782957, 540660544694492713030, 352796345677421903691972, 329140918134998145140539, 349901454858467947868890, 332282021279654726690027, 795250270812149442830891, 56221562501556624011234, 12172664591692669353500, 834035330707740421204086, 501412664405114794762453, 909995863992730180779961, 528081652996401240644747, 461473721684746888611839, 56794090100901502839960, 1361915189044780263063795, 2196159827558291085205, 1330066599906918728775040, 102417589286137045851534, 1362564196440302876475331, 3302946288854565672503, 1313503459587561728271032, 1446521865092223418441273, 40704297022060905449477, 14310253653169955259, 1108125100071972450083037, 1282825443787290691389193, 960425651394449105971, 143590686013179970003713, 1266455071673374244477406, 1399677712321597355133328, 1295109873041342140826526, 1344715116286441733999818, 1218239371798006041300594, 99253235248816362404601, 1412273791328216899938800, 1414724346502135183438841, 260172324720386821205, 68377583569186344202030, 1491842488739064849285059, 1532349288479326000889558, 1541625586960476111097319, 55743582507090982533, 1657392018736653056527406, 57635921175342010824277, 1665195316709138211399046, 1624004546859268683617867, 98520913918787163623114, 99562452394262075082895, 1517234341915987556805211, 1620119327635862844800514, 1688032349689518913229236, 1607011006344353235701994, 1666326080510987885090992, 1429224676179755140559749, 65710893927916617839020, 17892969937201837448518, 1218779065096814216437318, 7430406092791151323253, 1279534609498603958620101, 1222157849915533912776655, 1353934867457571073082304, 150139263285250214196188, 107282306732683646408315, 1102976932216825440108595, 1270260595318731419009819, 8448489385899855243833, 8355408958980598817359, 326574172280557521674488, 1628960524047061865322154, 1006592099812379635877891, 29357604007859786499675, 1593156764347722813, 1010014709888956286813607, 279215594703906791550244, 1176580881095613950840199, 1381202394492758072003730, 1295222987978460440111893, 13690268173571709342079, 409993303848543850661297, 359765900635564565713300, 1400508121612522213476536, 1591487566804114618358652, 1083434282095997334945199, 1626692096958228134500206, 6109826249327351653264, 599917038273170010024011, 1682511386062105046464746, 1752365548946226504372525, 241151246309273538139770, 307123036101842124921582, 1624576323852700025722476, 1297950025634127145562136, 19521239625582191568828, 50416563639660948107462, 328186587164668708683327, 18984265723755160220325, 940534580751032614899161, 359608904898606303466107, 389031190878612617317096, 4101778255505897783336, 273311163716861126861803, 334388981656140631061439, 1416748406441531243126433, 1245961210823970397889204, 1068328032958290787341906, 1230175267316016929321, 41606041475080855042173, 1113672313934364725034930, 933452519915088462662430, 71242788103472445101097, 1191375493851225611420954, 1039096482789572223548107, 18847607417835709527619, 1357537440485312180422449, 34109351807180848843619, 1153494506594648560292953, 2219834548521999133034, 29225917749583749097794, 699832833974848156963, 1407194237647049058403324, 1441472034639816495632213, 342695735674143447380, 1383514688970751758270872, 41604294085772647883530, 1238673644398801384628030, 32641555380236870270064, 1245200549214127438284662, 1115294218040797784894795, 93557712151073971483929, 1329626669882704202717813, 102532953090627249104336, 1009520281280010207377559, 429381171276793117105, 982059390546126523, 136930273986242038467391, 1016290794708553650735898, 1085232438241384678166959, 126032914434544661706984, 1005307854135440095902957, 1023573877612265570217950, 1093382962769936105586152, 1236917835014048715764776, 1107703639922563188529390, 237113390297490270027, 110075057594076940386050, 1116889091732336915449088, 1125049830002279509440827, 112672970413742094247621, 1236672424895255030694684, 983047750041773504043810, 146859234824348553188977, 1081730943573323480638812, 1353844608935299670056, 1132730845339859793608493, 1147529759104164451443206, 89307238849267907470, 81806055370867726286382, 102883441977899486960044, 1261090171227576026596596, 1199356503554042049335856, 107662723094956163619, 90328737938307143288525, 1271897365397982423153924, 87145522583909236729528, 1040569291538456076042423, 1146656186877244946947948, 107275802828523483653087, 1292130258763452846451679, 178182257328345348911506, 107176326757804154566, 130082877691726156870066, 1208279034909514701880539, 1272475645618841840246589, 1252540735992354957194630, 116417440553798264361040, 1154855246882456548107590, 1079134690455053138020669, 112852464334121969061145, 1247981814129187135839541, 584829406728321259, 245625840690387774277019, 1106478155502112418665173, 1103046552869208482914779, 93949038906514720557239, 171189807375548109434169, 1366798228368245461448297, 2211852750204365394973, 1394186707377999232476109, 1180992585365511034546319, 1144529983561897741365986, 98185216234261383349948, 50125177795528050711834, 49383490064997410072353, 1061737087091584790387104, 85703849227900057157276, 1100618757173892391464031, 1077645481293917649094773, 1091242762315079120018322, 72438047453157703210987, 92401836247404978174245, 1068432804860208241592722, 1025825245072730811377278, 48753491209101666492843, 120332440642861934047534, 1066131465482273947951971, 961281168862703948549474, 1136519701325218896100024, 46424103363042985453169, 244250244857190471463488, 1057002975068886997967859, 1130742848434211739486397, 988570994934136089290530, 124217354030090393146824, 1051945721011010221789605, 34412786711888060105813, 38635487694581108134631, 37754511668789770489091, 1153353945070006083530948, 380864379301120468564280, 1288550614007385594507265, 1133262450495046933580136, 1390376587220291734269873, 1383649110116005408700208, 117912466122439811230, 280577934760400741390620, 75200763955173442630, 1152731205332019401736404, 20437896382744235342, 1393651679928970381417996, 969256497273111966435001, 245381384320428641805304, 1093842528094757596879069, 315952880606277427861468, 299053123271707076921777, 1054396819570883622340313, 778224743316267335309979, 1317405915446135864896430, 238412258167182719167, 1285284621592548051000990, 250772664010462242477915, 246543621879327890155341, 376988545444830969440659, 103159229286586465120, 586957823276240667178901, 254181960598654792514714, 1538496556202423868094633, 1222664302481901582153740, 1143865756562756322677429, 1196516367058677983302938, 216196043550595583807426, 1461319200547085152945114, 19880340772545939807, 1176169716388875178439016, 9124302550000482571078, 1076165292431821810958286, 383197207871199581743914, 957978504268400447436, 1248283015019181203875864, 1374411128357372314606594, 376817480673309912119845, 1239153331799636643136792, 1206037336915529694720790, 470887408543674209375, 6854469899491826790663, 309048881904635576252166, 363511451656880288137721, 5956903184005907823300, 6084806206325055355532, 1185137410066818500522512, 311355409833555002304481, 296981000816507370608827, 33335170164566246657, 449842215550931060731191, 638085802500634057902804, 1054079224937990994905444, 14777509579660185033061, 1375691826029258267156840, 523548919751665088939988, 480518646379239792819328, 1234705093964938802390508, 1172608576050615006016247, 453197126481507976203462, 446512613864388081392845, 2765924215180970566241, 97700683427787050437, 437987785491007650248947, 300556973694094646760995, 34362431939458736190, 378070509245345421966456, 1455828103146777528744578, 326258452335879890633507, 45374531212586052536586, 1198315573567984471858035, 381977833065860504310112, 1245215969904769777808929, 16985010422266026781292, 322328953051017609633204, 33309892767305301236321, 470519143520126468164622, 1610303697308529613567773, 1594287744108086574546098, 233482120914924329288197, 953381651507164708121588, 4916388239268095051709, 315452533491907266000512, 973523172610618007909589, 1084370395896657499845651, 462185699389298324974430, 1075724331527019274646233, 1085293165790192720349171, 365279458333447696277863, 12965688692449299960224, 949478670651051524436602, 1731149650002041165573224, 889252699468240158110353, 923704660037580773594069, 7609594487785396487648, 335262841223357337806588, 10680760999203506118455, 417955212340900471737767, 1748218256436923967443380, 609970128518858838458834, 388218687369135061310574, 1199880123937069779524944, 293983197407468480, 342870879007338587899862, 1390822858272577751604080, 385188106859906750659491, 34285063830272786621442, 493610934368326058680440, 1283379079740129066161364, 1473327074118629146737650, 1481775646788572783474822, 1420896637904990153581394, 1631802313636815155200142, 475411510501732685040231, 1595086537480875708007390, 1581676134071755784046391, 512686327977374207492851, 1670440225906557442369937, 62387275128592023525560, 927917055573699948693120, 1255668323724643767079996, 1134477949232045678122969, 27424226668078454786937, 627204345075791086596393, 524884993335298558883413, 624660476634934637131698, 1690853530572572434919880, 38410703362704551010281, 1294147363584348301165999, 1460009605577864309366533, 517322854907083390725947, 719794224562906028981578, 455626722999408536683, 4567251797105045675628, 297280310652602787763219, 824244804727751429701450, 358997747256089026171178, 1470195939125781341025253, 3908393888858566346233, 604548208181128015604928, 322604825101857198509694, 399952384209836421353881, 1258779968222136483784920, 396121387388909773141207, 892473996706798901366351, 1356017241124404336909599, 102350992434912458675964, 557845555601364720811247, 461108222110760126126226, 1122980799725422637469023, 1158872687277756827678535, 1345859463032398982153880, 12128167588886364492099, 514712855960963304720720, 19739790263401920910086]

private def directSupportCoeff (j : Fin 791) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 791) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 791) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^25 ≤ (100000000:ℕ)^8 * (directSupportUpper j i)^17) ∧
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

private theorem supportThrough704 : ∀ j : Fin 64,directSupportValid (supportIndex 640 (by decide) j) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,directSupportValid (supportIndex 704 (by decide) j) := by
  decide +kernel

private theorem supportThrough791 : ∀ j : Fin 23,directSupportValid (supportIndex 768 (by decide) j) := by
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
  by_cases h791 : j.val<791
  · let offset : Fin 23 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough791 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 791 48 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268504368081082490862760248876148602709590730386459848321561168366195981486590330554125546321517335262195871974595556535253450313407311965459284942537124405089678998202944534399992317469700659279479854673157245899406325667639919932864914280841472 (-94113901977353908653/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3267991764471555444903670542182228086573305998313827587229641583905885607302038589153740567090415162211613467588967318114853007099594248832805738587619082779859154341816511849160159757656178543351594006793423657317808807441390733753243454811308292 (-23524785103691085387/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268821385282889832452740175650402019251001964133771451848624456249512168843899839698872396841306511794787092748094265154184570853837942280403570442261603647124218187438949052853902981714789451514454248485413294325398566119509641920311339320770819 (-941230320568022031/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259430033939737458163104692862572707930031217768493152074322788844145325072250325657305758431995795141983993665431943990261904469104863417158970125694455357596509679379818861417294860645190902664262776519232627074580671747247534704697440213164162 (-1877052274417260141/500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 791 48 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267765338497082793670927022468391277685921426579634293917818448995691782323856758202638761748018522389883855091860787744745658897253580843482393186733090279749340884242056506131550382447017886088137095549130590263051998613879527509138205035327616 (-94092621368635951209/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268248509074152106501765506930765562862874461650788730601232784855035289921367626130360204112626385182319529583660252347556557874126825213077800485309618541051364619162976112514289850954503295096537157830785396170366769569511660873464532696989956 (-58816583381385411/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3266937020032316777902681658685112858969596562449535838308474128297592807293742556224015757162201117001341194510048926258063133268300621939773279314263973892175886102502733197033858169936036404645602544660863608686438884706510600324380587942904067 (-940687700458151931/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265044658373810508033874394590844986704392618307815220359183453566524926453997600915349075642425722979155598564639876809677542512542608543896891424381563519020577540699034725613428578572818663850599973710748681098664392219846542960100429837467778 (-117517854718338987/31250000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 791 48 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 791 48 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3258932876160517393691286493931224723524770093203832993854081864263231542426969804377816431007127583113023405400830417136426588900895292781091708927021738255364049365671249073831510680233106903193084980083218101451963912637212735280794794448552200 (-1876765964482965789/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258932876160517393691286493931224723524770093203832993854081864263231542426969804377816431007127583113023405400830417136426588900895292781091708927021738255364049365671249236079406943021168923893503345036948200090692737781440290392823946060661000 (-1876765973020649613/500000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 791 48 4 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 791 48 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3255027633692016783765360865193287406118161793167574206516254664838238120797598377999755965886395645830462349771142839559787676871920098262597060023055328843192844164818824007651337316242166599853018218967020732682997447673641698252743634366443648 (-23431462725265401/6250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3255027633692016783765360865193287406118161793167574206516254664838238120797598377999755965886395645830462349771142839559787676871920098262597060023055328843192844164818824167178268946711383662067428717404016554287043825675270165329542888725360768 (-234314627349498807/62500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3250539539040061170562483321711923822713538440391480650171926126755808438217612835095345517509836564759442017404036413394187711370700650754717611412322239484508881792564067804850345170826086900213516428826240498294513656620396236196148605999808775 (-935966173435643727/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250539539040061170562483321711923822713538440391480650171926126755808438217612835095345517509836564759442017404036413394187711370700650754717611412322239484508881792564067804850345170826122896439745158781223336114333013349938023355086800332685575 (-1871932339264311609/500000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 791 48 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3268707612286628678514113957989119420182175160688922976005713111957407925966552706480592449880313027454585667551257821912136274919263992478989041719337997779924482338502272159491490571741978807151711376892036710401743673995584680739938113447641218 (-1882395096236185119/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264156874764708032639288765861741878422697924175581270242361013920687307989799975902025148995419629240473952733236220351516041256778545846746520214753769615691744762246500264441240204844057278226071024062765021902562248057170045598643198731481216 (-1879774413677539287/500000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree4 packedTree7

private theorem packedTree8OK : packedTree8.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 791 48 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3262920192509791378339615834070950974003994887978370131747338561022655960192986138757488603414944193419166701584516000342078031435182755031629213396367206397900352381329635146806871711021748928820414245344090327939379351840485972858667213864730888 (-939531105344884437/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256468966686773663385156773876181167729875919660927824712939312102458052830503919158884054123407899954512545677775486921326529844050768687824512048615137178759812002784962159113146590610512588345826343064496265360997469513091548975965658188837132 (-1875347028623260119/500000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 791 48 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258111303850978559959120927234838995660886174200710197635659486073680091829836560531674087811893448334118931827452082282223737755414927769663925051634475200127480705886487960987023718368922346417612749546626415458674413755144792186256908315689224 (-938146415214256839/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3249970074979334500434493829544026545058260226123991645951021752624625347764120070096450754552875812754851161340004792434329701360494981253536361170383968448541751481481756750122857339809719527598413353330982081778824577335489919681412267348230408 (-935802201837088529001/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269000952827812371209055406383280474871387705113299025507480630157942315626340347592884518724937590400195730953404005974957975169475234288062929701772273797114036454129307280710274748186342841276178704139968088781845642387162692153736224881365260 (-941282009626508907531/250000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3265963151315008660341509364626867475306531546997455640450397675604292122458686414367062285259585737851103748450497688417265765636594219556267716125326535100893871659776615547512327083418078148564875042788247355682731556498522664462077395924996226 (-376162917306376173/100000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3221423159127195361318975508613749357164875153846355550422728580113265440138543635009155600477464975248366239238343000895828329014135364547800871535082065943602732156159612660743665649060715455858399324242517523609766503828181012786624189624152194 (-46379118856678803/12500000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267734056132496789181019807129382443323836396642140356186895065918602755869765913129260638541659701449260860686007180028645572087576882833460955286535219707588164923453740762311473032065020553071641099609990355607628917212190648063235001366737026 (-1881834399797799921/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3251931669381444764316590156889214843552514455865935694863237132172436508893800771999436919191269599824490256105081995358318521012502384159256874264864829746214765242152519343377681490600908948087540866062687007125504335105854036731258247427895425 (-936367065615023649/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259939251448185537271467340523011096857246937028821067062747252638849678901141194840204779430089055907229180335920963552800898583137220012601935476800350364361665660579576513918502974879748947344648587267768352756921247594519135730838446424420481 (-1877345502689526171/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245852602113962563634861545584509003009967898875018641881378586143105520598577095989095915871768840348570403058318284086525545904888136840953213740187695225718022657228999425317118782357695725186560462960858669749703383481515414835987786449166465 (-46730832203366302983/12500000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3268607019037645276764299074260407177298642571725880886144780560480262106150553439513232228526905953676492026463477018814444496853139691364496829725054306179727102493282210183497800309527462002624022224382216019304704958087308667719165272829644930 (-94116856147046480901/25000000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 791 48 4 :=
  .split 1 false packedTree16 packedTree19

private theorem packedTree20OK : packedTree20.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3232993596749467616075285948200424548212192127380690375410467981787184718042803520732834448280217760228939841547460423986460533804682082685315162462556499139648696043885058532635513234949759574722405875876967590723832574634627807694306922679140624 (-465456990381269733/125000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 791 48 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269801895967699608826792369981747354836761577419044631275379006443336341914565911637608934319368723446065054644020772892770284574274925859895094590265976161156134294616547296019823550342966793484341977343448765808859520798730342571295612715565326 (-1883025213762309309/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253042727286322690136002129704710176032672252130845515649996203564466096420512387149609205059815226030113039415244704781373060911122046076986120785152385736958476630481605358690962509562637603323995109001623978444658967677011497927431011673473294 (-1873373933453390949/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251791979688462085692150997603144396456528734456183771619754175372496975851201495253179722135352785811999534378439409036960740313342960174628779090383802172821548339375924655069438528983183310369979025958786358800307043308755086912362475088150798 (-234081712145797947/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3225030450747657791223073439972506153683133573421509564861328860794398959919846127305230845584189315776467624390786697858434636460253627113442776732531975188196064891738027920816041086842689860506949978567931699129832613960806057382083217427955842 (-1857242159041258359/500000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3233975071170738250370945350566911135866001689033416859077173141264975787166214765652230974036971492941479986172647334054176982135613930919727709483943247819920047613901111577997186194078006402733868769568700205438619881858612037065749761890353424 (-1862393160731119479/500000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 791 48 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269641837574379278217032299101756954333235618383671020321430428218997989617522803598004565440433446358396322677007481138702024152627572180538703573199701113710581561811904873907910267264797256745711490267353332181056465780512919014986929472962830 (-1882933112963821473/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3244580548126233696073177745928601827113192773138716144436796477761627013626473560639716286993651787081573431708543956245150729868828137576109729198348328126185700667420671289406616413121566218845913964169544261784402411326437182637604325577097486 (-23356258330017069489/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259707616087437565822509196403486518604616718639438777746289133818112817929528267519874513724865964029674027198711881168041771937705359648418831328152748278570534520818170710448935944108217780315065436574885143172286139503796294959268938009968910 (-46930303608903837621/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257153714465781997700751831257775473756094644313840115518668877198643824054335997845874469091538064377990789828015153206325297540489285289532904856934907212564690600920294539745443232085848121229031421345444944058622317390672742808864675342749826 (-937870678079345889/250000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3026359487272345759319402954361781827174807121054099901295441758380159914042401144284124671931408115761306546397533182713464534711942184352196412903271201227731814411578569247999941825442092453793984028543544873310379198417819289724516508058419472 (-941101748393607873/250000000000000000:ℚ) true)

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3259832979968161584198209965149473344409448758414449523864467019859203251100575272857312381588001714449388653854860423335033489845877316547495118833110119698423347171613971399193316507592145372179445665572729494526254118604566558785742105539936528 (-58665134375166117/15625000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2750377715130097350841752438853624081513064358893850948482861658093151843859320992682907030808809545589283250332132007854159980504843693976133657318001435136058961854023535668865182202624768560353755389630325636755073976926599953753100982029287694 (-1878111148281706761/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2372145978934000030242288905411978573787961325990609917493827053099403751640420641253408091646329145145396641388096649678422345135444818763788038151563366288132694377643622955207003275630569590876293522686649149573125822694329517190942241671328014 (-1860765925527411554547/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2151101873516523586396176441920205358992184700223175742100963312044776696161776651867064014393964406767390180357175405335689974005044829265697178216360332643159668625933680474977237446225348959932174314973682655835386954672761354016057325821583490 (-922184552135212287/250000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 791 48 4 :=
  .split 1 false packedTree25 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 791 48 4 :=
  .split 2 false packedTree22 packedTree31

private theorem packedTree32OK : packedTree32.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269670176635718938783520142272949804921203691381511526745335445991164951304224895174481215131872981715505625708642402657627397603103912701194246215455602613656802787758128444915857693519853538440796648480780106470437968638949592200836443194581120 (-376589890108724253/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259157530943656602045345970440444499880437882055210930585239357456580202596485751166662282262159774689124201787741793141849742876278935658630060445460923749012986094083346194957615730493821817081964143261157750935207676759954384697326210878013569 (-9384476718174887673/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3222859152501019773499575496656043005739363699399899424921533913006681986553999143381887908501927045486206377354344276387485865254533458363040349376154863930019006912196293180527497356718499128390110553262091879787986689011491759254732041082642707 (-5799974022005058927/1562500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3232820697218977247677152387531487002094477031496369323800954629324999773713303388956728911388846862714681622220588697739013610308434682134163846369291161880209323812508231567512684259948522805931476848561569683304798080886711743292673211452260627 (-1861728401063386743/500000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3264840841135773935441600623792869852200396910354171764433192918812388640429551267185766190546451701395998734433936312767286110646573117778562008996055167008140349899405418362574907631864714400836207533006879789793159046143617879244280370353307927 (-940084117119999567/250000000000000000:ℚ) true)

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3251691230157890168605415570830599912796572730127784747934020555720059687822415926294922759441352994459374633245291419422508211052428546310700756815950440298915019939706846756691709873664799668089624123815373071003040618604357440645267106790129939 (-46814890423375017183/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3154694984256934605072932464311282844641134894157598389215050383311253564464942739011508836218875001808624061582952837021608533677425291436941865765028884555314539416093451467743511856425412415765032797470385761688056353646776304238123504543838339 (-1871484263833603299/500000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3254560586165469845898832295902302470628060830155220882284309751166129982329124579595098437962945559668751322644142001684317385828762332711079375439733573467577389244123548411601479792664565765019844680707893381330465207651343796268420988467196190 (-937124006395327127013/250000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3240038249810079335835934301887327669922651028857933316279807479106195561652598013344733260362512871806853756308458129279885823318040424905725589676603873992041077889050876159219121651629429890410423754871215124703939309931058086144075162987258143 (-9329424395513558157/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2041555356528701578050550080512632625552046555944018553963690838640682715257163825719722590481398436677100951747419178358187459959997914990032536603198256335114632903093131012620659360385444533621087146500813767698887700049014002601173827667128449 (-29377955458792460979/7812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2584031931184955613062569165683816787258312442875248381454423943271092381042094209866162685540561162272611333186527145112950599124923864364586182976700002524609230706463379367303764755298902761325666657729560674365852485216165246778579537824538753 (-468800574101803671681/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2236170005333517639895040231259838945403572102346042345102143020195054615896947027513044694224000553370458344947265955240806466722030051709042241508733653676834358729343863874658660875453063637742517654678161162863705737856718692947893894183252258 (-188106287778022274673/50000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 2560183126392476575753470124749379690220053550030020595513677338390295917959615837769825596822568632076307203060284023997113342719806410818598609394865708914917324907705244196043043194661995267921798889657012608772668070610960681469507100225732887 (-1876645923966178881/500000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2849585996678366463416399944138130797049879811731546796140147583362628701947589289838737827896872464113956283237064402984384212098685068192084871455538417267994784960635959410663314472747765236663310751480783356625350999359147592814794863834775680 (-1874735399614869891/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2601273567176255454941823666835537960438803063853531814427798529787671017670318619766205951665652066727239709496387131533200693322390780284443945989500763551493594443644436395095069124390662604531715247950544295700781215078317292885787569443000449 (-1882949565544565733/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2434424035578254752739337276375591044474140105067114145109258088364366436824836599473925599786031959198051772214180534522868004197683971000444222028543055097808872789138757455507482196285811314855636781394940579432648325189254096750897127411843351 (-1872903396922300557/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2151392661458431858319071206898677153804734741810081308444026554840209465463304802461778145952090371181524802531756872443373654998659332127182758858416273270151977169914604549563674745702931065713273011110180923888654566208889032059089814254264450 (-923271911821455687/250000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree36 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 791 48 4 :=
  .split 2 false packedTree35 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269810439361191518662390825345308247497146045931567420737847310836509979463986973456413859809405513825301044652442839461370790600404589772433472050634462245675539311738373667554977996930947508385595736887397793987193619054221009438270472868233489 (-1883030197968349851/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256741287354335231313745796334729929272197602818592557835699605182070665091356120878094843363778628082785409105945405566610263100972599804955485288405898319002452120221773735782470840946729955192896395471308108610002541391898998982591650232959269 (-2344379827517680641/625000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 791 48 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3260710683414820774858179627964144076899331919519829277520555815445981205478567151458692996772031700232806714230909413648485834932062067744599794305613749096623382538258431648010820939814168154481226718164027424516960842741636905048803568627892353 (-46944744041388237903/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2614736679020210235805681151227472940114954698560065916874446520163794715146342816041029907456567337439828992766799825255678478165371062861369128296168535925251551386655699373906630716889142008930494159873640836627835327086984941293937860286554390 (-1882149346215073387263/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2742012508695529802762797961926109859359728560283807625807466383679744691932153171071678993391214636770735481923881976052360812894785017368223164554420979814254215611495004073888910264770622180621460399082540379706869761655722377546422439622115606 (-936873192071466929589/250000000000000000000:ℚ) true)))

private theorem packedTree47OK : packedTree47.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 791 48 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2809583744593716394397575077996580689562731867154567070558640967318274777284641230562042810104439020771881096332206150162090681570914629085578291723147643835754245380016473894420339165708950678207857985432944742434934305807108679518921549153923202 (-46988252676787796181/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577397647528211209081242989101705254530023424045630451559272921768331253506164294389338118245234652074734255468395977437866798736675725057749796938442811760703828497822988597917903774720442380379834902457153408769939909307352092597064800225530138 (-187046973626088548217/50000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 3214310445434890863494999436784203288945707118495735579490503982494595301410762150191716485017179614461976243387646042430576127672067849932459604491616980081148247161750545641850232429815743589869424714320621185693348692795590142415523682753347870 (-470749929133450929/125000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255783463546756592247710728990839344859724702038358698888659174995462939353759173556548924715576454522148902947850480381500743054149717672111824855849723305244657084438925466366153832610978546419563201942686337168352931250344434003831014089769089 (-937476138166957135563/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1126894778485383449489608399128403471137523778521716672684873948775300541350285366521924460514040483569226399765961162192982522909676050063443554723896634271732739340322080539558288505713846973242135821375373285107941333135188346140393574822428962 (-1882025956405862727603/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3055289240921885371048648417747763006115329041656048950988934226345246511466633629265086140089520502882774337081278423053234187450615345076456452258506549640873825154863682360706222695092292874021866999128258092175759193780097896452978135597781121 (-938696550715751479377/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583500741415805223229572647318083603670751830729920004100005783811004462105000114481394931465131163950104976462125549281889785354761641500374420639693205914438517510071250567509952018209150580171164758051489480461678976787076233259952619516588322 (-941413672584137874237/250000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 1997274843871279838237924309368254678411262491925058954011747859339907096178578316705745693098151650669443513511999943458009415163870567608573310236087772340684647063279323109648581368605742060074201683993805106828264861969429823513274587212152961 (-466181242756885998597/125000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree50 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3174594735642334737824187929829682122022990894446297469640287267791642760042652445022899220872662698849996479238700566573613868087403616521135170713750036852953323331426725308246474436158455303105871694274778724931273063779299013573732515048227112 (-1878769469574152751/500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2934739145679380059844833290718311249523303931883186449048945535971148782726155251119285734640114742051213903877486643523156807265313632074250526092214518345159123338641260876437888306097091096343375513139518492106508102848099171730394959711764611 (-186062315207406833829/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1752363596621633596292689534602454985251572366406970445945126020190768666504015367998776225007568586565945754102393507548479597698796729102642701705644115447542132130581523052820985498225010885643873908733480636702443154366909002911804209048498306 (-9327146709964039203/2500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2908073235023666058904944605136122801455381024836685789670558905995938159043754810611111664860684764192371762155838769062088393090144461922878551974101530131225024564791494357667681383088901849614404444960927526488272188813711654845767648286769433 (-1881729252069325401/500000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3088463159711021419887429261316151645511488204205355536317683114870014591016993789638671985847272829566374833297955003942683645965429724785434582053868939058518554568957012094551589871554604430576231284836215729888123636687802527061978334563209347 (-1861667302252204716531/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2378201083024613972685134216764408478980448541117864676306061891809736654612437355316234937368709464255858483452963882519982012085955502015403008493503622840408656322186595245212899820836721991706577376777519539387568483225302182952305930630549795 (-46932253378806824709/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2928567976462543914407019385196532370733952365914275006367808314510226073520831810792308892566356000628905099547988500653640740386223925743615525269659434750806104863363167455730450635546934518823697240498073862846606329964067239372286807796252971 (-18769931238406906419/5000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2646040037432404143348714322974226239822545518470142183917102170450523805956139614267895258336728276419230628856657980819270002904293946382893660844691325095491243336261262635028827180796168341463617547614761213781825835875964626905646739478761764 (-58500610270561249899/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1173458955851409217234898988321880802628965706246735186567872646359497822035614091221828742587372114746077978309541721907825255573053756586189836360248362995667461434680176405355748620419370118510896613328907765602562259367534464742933068674384167 (-1875670455026362485717/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2569434840136509281190705368460565774132700488489941940071350424580909874480886072760286886888446450397918249012799827309275808570150314922748621206710945213465629771796464593619602309154703560889617527858339701535783676734488834741901728916766849 (-233851539855285220089/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1254768046625730168984435993656665290220293493694510658001702943977304539446445341515089484799382791631610920779783254205883480618434619244320602466272363622204773645092096771424639156834622680053727311844727061220967722491061287218007398789579047 (-233834413721546020839/62500000000000000000:ℚ) true)))

private theorem packedTree59OK : packedTree59.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 791 48 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2748515515818127618317113134471326128636534394944209979352966933916337118570399422927749884689629298120515994862948346208529924203035045188864225772285127814881939664844496657783935574883430111934777829763412726315648672504136029373149491183046947 (-58529013849418251/15625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2240338217621214813568505164521432665187056922370375479431190675500731378209541422054892505006653886443660383611729638382775995914765373399469908919434395460473884480979986645884881437996389841939306196543083353920494900431252667708277269093605505 (-18773321030953921371/5000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree57 packedTree62

private theorem packedTree63OK : packedTree63.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2509924374138938928497773202772804440269259943708002976646998700664325230134179460815061153137039382946679863985585860546797089481121873509863818734762013950368331660688636684124225625111141293963472264987480175766983076091145031706672282227081497 (-93895670952731049/25000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2385467343377393626946341965464269830696859251671169370694391002597238281441017553881153063189900339986357376579767095568863673279920461900395787712445065971259286485305276402413618885797847531274912354387924510127381033170030401907636302588453146 (-94138417400848451667/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2373092654654949165941881855465723334344131961759581826497705238688208346892333549010212118305478563216227252557242754279495069265702620667060862427620794782975009852056244604363278924601554568955771528886667136566798297798475260339898750867505427 (-93965456653378778109/25000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 791 48 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2706161850956357231500840239101672955233463357068665144536256774384572326107800843395258236397825778134829389705440448643958887102387193144450145151825541958362538940539449831419633193334863673011282775874982676139003809831957114072544084645040428 (-1879943895706295294169/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730599666357478621500960629214495393369391101744892961813005802154982277701797175692825705199316355618354644546767374812041867588711679495618779285055603770382229727082544883353745877349963684381626249486190328067385127063853096552345867595247916 (-940957240561320068007/250000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 791 48 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2557624327947721808878545926880704790453316037256928131436641375751439219716019052773583876019766044390263207342406874784826167755452830235549371703435448312434491134444072693880778052992373069149171511692748701345431737339510610013984757979353389 (-1871520232961099290533/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1207897661534419653291892090402810354933856403902438743902337886106048894776518047342359065900143508704687656099421108588323336479762031714305204569123827129490169520694918281910174539026096483512585528999318426274997373996763791871595624535150893 (-938776382201203116249/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1201759832389748048867735425173406371950350923092181108723086177638807320737184092368833809588210724858576845307891373796869684458599621015051456081095509542451497970984997425406898752637478468081045115833394199621280367495366563617575582719275309 (-1883056856633737492149/500000000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 791 48 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2757554113569621984212357871984965788093362713385877954368890106152648984009281238556560492633302295336990653883629430556501188991086237898139252548910204599054299342298870814693657083322886452197019328452172892283253133557466766740509751695077676 (-934935547900396946313/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2179456224404982326326033880017380597560378611527659638644469977443267677862745809465754532507999545923273325181276816480079109140947077292308590312502389352764198144230982357121752331164845003455524373861875419264443804827473637200414676230557824 (-234279278572603354131/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2281123544650826619313242227288516587475689766168411524043735559111593830566297096668533213363731509501487044033322019218494477856187345343884244473548822108130949460630216389256082785284456462547879228492612158900460676637854276458402431486558508 (-466299146466633333363/125000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 791 48 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2408035602882514981256410727285502182699579977221121660754343455628658786926762750652600428832058663206976811840937241748280737878588970968509323878744268220197896806226374825557471818770714633422765201506794825289767479345998477087329151955415327 (-937036221621108729357/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1446103282582275633400676773821967213143017421703654580945357785344824743779743393633801533245890306048491606503417765720365194437315088528341825079834232063560625925908586718749897164639878308403909941620026537826067780607885241259765230925386015 (-1869202517285511052293/500000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree68 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 791 48 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1843733158359287389501286054455652238380896840844499256264579160875237473413784586312295877567816791177284059578401289498389316081751908186191232287362252596354711269086454737688700636274823697385890620164119052922498381576047223345150806083547421 (-937928517022805096859/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 975380377736437610360703255097785478867846771748399212713682092786054240965730320123708690722788519864152148763404606085513574904323023335213876620728870732082133178224366413149630734604069297370396601768073191752667658486567544870025047085768834 (-1870960534929757535181/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 722298208113375361593333147566233907046724301541623528078388720762957905231923392748400852526317886415149626873291132984523492052133413143660867457021888353014597158192824530363215644813639358076372703229117030602780896778701933861649746790936861 (-1871227508584460864037/500000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 1908823476137540412215877127811595888513097451384023061634881397402010039702197239233409487818955183809116124110510296465403796730073917605556674826739922052806007349625354162890056437870416972109321546082602124334611983457010510997165595248460055 (-1882947024200741901/500000000000000000:ℚ) true)

private theorem packedTree75OK : packedTree75.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree76 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree74 packedTree75

private theorem packedTree76OK : packedTree76.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree74OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree65 packedTree76

private theorem packedTree77OK : packedTree77.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 791 48 4 :=
  .split 2 false packedTree56 packedTree77

private theorem packedTree78OK : packedTree78.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 791 48 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3091144274545529829468345314021474993706159395967016470158279747730161368902444891735175970250889575943227285746643031400965994725603583955805411533490726056306033087403848167333885504258807274959586495112740108635679322873979164895978618072498452 (-1868192170516358499/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3088363946949401602370613200223063033496316254342508082244945559279723612306139143438612987796848219200855903148873785654929187995127251371611201452409605705750733993115284015256820589238014210090263934248168035534534135277489282324014656878543121 (-46967317192196278857/12500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1572640473377565650226670270710184783497863662189714820100228523898354135485021980868307112640305772530867581147763739047126429531929714454707488585740358420461240773683487621690899115550636005276606278787972225145082652059396603019516587057676566 (-1873355558469990771471/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1485696623891215955480991846276508373135115137643207089400319887789694612347028212441625688269031506712207612167388988971424630224116469583287454150534958739645097866784461048520911893009319935512914417735133346437354307893897584063090188925960466 (-1868295935813303690391/500000000000000000000:ℚ) true))))

private theorem packedTree79OK : packedTree79.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 791 48 4 :=
  .leaf (decodeClippedLeaf 16 2591085518343030953683329832721294428356570711884009369932429912785687799914334284488408773329830380925573164709276722213103605071768336540507125967180871846267009592001409745644798773735016111929847165765637571559996694849473739121412699796861058 (-1875289811214449433/500000000000000000:ℚ) true)

private theorem packedTree80OK : packedTree80.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 791 48 4 :=
  .split 2 true packedTree79 packedTree80

private theorem packedTree81OK : packedTree81.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 791 48 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2876097683453388902740197972475612611913066002974761093118418457439538358815140022388192898380154222320696033835300331015734207326101565148781144046783820081630421766120509228659266630948895852564008602818492016938178339799381839181895852453953822 (-1860422901366129669/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2391825086763693874570411999452514084273820429052225761828345728080405767835457610343605421763264268015188814164474351920443215506728860048558547274819574235019617708280628619916976979635140248679792278223822950934809630799392631742254944035438882 (-940919385330232683/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1751650613969011523456020131362909990314387821895605809246926810415071033454962035309505519779848732417351433949935722821605662276981363077608943155212398958743177307941776624225899496581700711851193634839492668278086911010784790293324103495352599 (-456344277898893633/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2150788190321932451898351780420933054951845346140092381158647571444657607850943095390238867072790402630163229274100558837013332911086251355750557722623936041219672634584174489601641012596980859828553568047385592441016702069600206096922682230472983 (-1855676902693874247/500000000000000000:ℚ) true))

private theorem packedTree82OK : packedTree82.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 791 48 4 :=
  .split 0 true packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 791 48 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2125092632047790786576283661822762109709101136439273989766341046581649653577729950469392469954313544122382691451750731303641744802241746529615618216626809827905623457946609316497898592714768558137929585495290769376370832859406259921072145089593619 (-93914929737271640901/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2177985328143109982228733233988293008934956699345958664445453505286462488830643251445447431118979939620705267597116961473295589244089741312577611778996036657534595190562794929665898090168586056718030633035461661243999461459426298609586240570499202 (-1872698725910129799/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1925405577779406289105227883937576175508154317059836132347322317203117510509899954546384438931025985130480773372005271764205488376520644897220115198792322434900510072872946262576366032786020200080874908512818009405585542958853605318809616576839959 (-941066515884112072713/250000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 791 48 4 :=
  .split 2 false packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 791 48 4 :=
  .split 1 true packedTree78 packedTree85

private theorem packedTree86OK : packedTree86.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 791 48 4 :=
  .split 1 false packedTree45 packedTree86

private theorem packedTree87OK : packedTree87.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 791 48 4 :=
  .split 0 false packedTree32 packedTree87

private theorem packedTree88OK : packedTree88.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree87OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree88 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree88OK

private theorem numeric310Positive0TailsG2S0Grouped4Support16Direct (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (31/10:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^25 * (100000000:ℕ)^17 ≤
            (directSupportUpper j i)^17 * (100000000:ℕ)^25 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^17) (h.1 i).2
        convert H using 1
        rw [show (25:ℕ)=8+17 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (25/8:ℝ)) (m := 25) (n := 17) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG2S0Grouped4Support16Direct (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0TailsG2S0Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG2S0Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
