-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_1_part_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T16:33:25.980226+00:00
-- url     : https://prove2.me/submissions/cffdc9e0-d4cf-44bd-8e2e-b0140dd3344a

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

private def supportWords : Array ℕ := #[990339081863954991335610095185617776838947172349846125768714179611844695226225597739215523640494277848683514759351473354488714581723964365766929144191160767339672187946293038468227557303263045312162117758387512896238575712845610234731158928099710415953398967822656902855626927537849934706505064439344196967211680970223620763733680963276192207884636970779198309095862781351754260779136552021627907716600164796400821,
  959244711950902688883882188209131614647190492110696499825414582024796394498672559506082942364488670103247578843125457629259335501108955384446577826471817304654694846795424266511937811340090087106721759912303374820359025097672854507774300730203659428791215846539243389977935699597757635263121005257119008198837261477868692181158045222832686237821115986655502841463797252490327963316675302008600597856494851415187582,
  456842539211754926426982354009995326688862342053762824919143106170382266646736062287153223006762291062279694340371027643666809494326891690529238009245479478434582873802604994698600272647973579905923310052273722796713118368451250178174076131158125744652498016291447108995311963856115837558269634824909805375816080815237074304411587980289587697058423164027974781956069249880545615451599116221142921249135204777910102,
  982306797307266764873455229819721320678552655320498368751530314654435641067147556543707162017780713288061219551044698163395299203071589853999320355713911835860884869653759398986552167067951429567480674759364692489284492274423491643497864010243018350165559434410885636971532291099643073905069237177250571970300331615485505004299766027594753077706206298726241873791823846381318307014885020882653324829574693193711044,
  997112526749787317097173133820998637975902924130319664190058258141186318710315626739209679669467463096763899999368315994137292602839978434874779376598795156359226628492298771820993235988526923897698067231218047191292816822539436307814520428878174916997998925516958482341728885574512904434213748908518303888328511994828234493053345419793672850584109099770664406879422924557208341380522596887136324480444882779610621,
  978413608145481590818442807880827483054223930746409205757124619422420187960470009798577874079300386739011345693816218218411169437513562244110462895259878959284798879293530007135634053904423327210986327875573055046356881155400708911972750932800289466581663051773393388240986823433513578818183120628087392715830307995539457458662075196057321241229494350301290065759524674945412962395234078692910270482111415148205654,
  1004549747693006182447975059624186887312513899483735880877969453107634796130709519195677005013231326519132665547542945381955503447087595783600534898416588173269192348518405416459366946829481101009367484334645288776504191950394704082190631118282387396267776940742003044358675235061132094989629288247225593470412346218113894189383084678401144999908203119277456793203095611051489368587212606315744199695944845848723208,
  805370712008695571901972954097740246135900871174138391703699546967050634670836342732320098459405120823202956825053019038626938278664199830759511455660113841630232867354106035653422542700941810847605085223304578923917783614814229261057713673328298803645773299064980214454882353331319665345624303970816571692784134731247614229088662263128300224188058533586747734666680691963048764664685988621086570930359559097169371,
  454368582812586979865977200331110377925595493467430988995803947319134903690583317253727773926780217106401218477347207793484683818789729433501338896260853011736986655671123110231493779971947098160422890004384409549940950888841802862935422616347696885717048615036828163550961449094756462718773218821388108409658719147973868642930365831113101504406689955718041508816321999564820693073483832327965827727899453315278588,
  1013961802007538214364336579358042323829044625520232991970266531248902484998608696672224209862174017630543923187980292277406527751453894414526811500800553854006384833357643318667509641414039654546551395767074248631630876825692014440555349760027631872844667584742288592873045934540200626229032601421568179286950444845063134922307930064084689771876580922910257999928485059162288216016275795932978002976297410195730344,
  494280295179808053448196961195635250139013093840850457666887176892644617543040330276273126320078614551640121721391561980229184596182130026289417462020632423346382261158639108939477558088568594061383307370663817391041458001198131137304274017922385172456048857187325234178631563663880716235222743061798676087228402040472738469837869070930766999968274720391063106142153704017306191581391989597429784844163733319360888,
  919243591408594354375278113047682462664826640389722277555329769542084369397026533700295289303269273431449031797186138935611500723179507649689304845027434821659332883380532889783901142945299352646908729826418033502106433220904113518224009443330125496436668793453297942830809695683693590085515948225625266685242081176010050958645779445208413160765585202603913398881401136673129803419265221962294607781876364841788547,
  1049011036526859193470013940669515855966120928717092140518378583980762066752656152938495611845361986562415751473139443635933092010151657220157068114339978490427085887753806425661223118501626123112755480596314168085398337976340794531024098065188962376644767289046794046665706803862013706684362412440492992556435915285656893644200955117365509328992898547862544452739040159257567334052085002339249759740480714187619969,
  512603293837631349741628877998032763300293385538618999017370790362154840440785430209847170299107385019534149242979469014691592377806016137372795491221181917067174287730215097034412856538142028476682727041853339379403312879593523519393783962881686236798907862337477710923682502796424316734927257021867676635104919696376197256668515971474853470727830373095580730437196665467035157953055652489513505023268450884940158,
  780963432283154083283656762151684169109371588150918671491664543769792321866254921173791425996858594870843768099364473177827338197013204719202042378076068279591916668577009795279186079926689196182968261403785475272551623159102520305964601842958602961335567437585659546952836519835458218398418666629873980494909780911954258481944549191208636566432566965544890819599631212553058740549995760827830014298206217576001145,
  1193601235989445069809887886505174379301693454093169827856228653434582657926624580025141462363736391905430704008663740659489667747772501862574803499751628100051770812878470041678943510815015098706078653495165660064417561593127423071636425823217189132325866843071668420182196280012250146088690739496409143790361188017519177757445227534973222718647906883979132923558885500224494208458978857946019182951835765926720546,
  892372251378739442569714011601633611138549904376484736408079968261525323305283412879805599330909115419861822315057309260489093167397665276033203890179766000167500675153013919370508512455108295772298148959789609804503830144772092208589668337579675434917125839921616146581490433591982793189349966581479970819414960399630506551479079306780488507257702690885228474792374959675048184670690774524756175237476589944806033,
  944394886902722374468744873524689107127385712804055844427120728812308362124219602507652577614777162197206062058712116071057342702532217770417260303307453636595723454826315937893010664882558159031251356264810127322294469480335543652599464011802803914727090138956320923965075197973595278107868225844120997077872151710413585468236616197898030788563951964938220444215592740165508831219722988953185298384337289193975626,
  583080562630204818553386730329108375373259964134515727869463070832503249993546374060574174180916771623228884887401070545994290410995393107693738711472580404258037083922251090202189165101906331653138960839659040913473197876117923914002903733081616502463052195463065285133414718619826694312636298898834268438397316655823352882916533405450063677437743687252754068963083696296809141125709289357695463259301348362728686,
  1008528589178219987935094619392478843459984677140646359451057951410301766083682548182973186108946832381023406471553432667580292168395603938135998321904535127691020369317830199074766799954226930297215352895469269126006553857727511109918766469246408826614042690929066467822611025206881934545474043510164609575551696397130358203511637489596157363482211643730482774089637537257724502868329910834163710931305945222567472,
  684120714430162165906256722822533830076158916744814259999476734834511470042529697691138153132630675937390172325368241385692334762463111438480469635868305490327956283158425291786054486241722658499367335104095682439302964589132737419111408164061692868317341117463363435031626976625372735591290923946885887945156317717730568784655005596120258880534855803340047989798447998782979607576476837159720190243215747382731746,
  969555710725975573546292441314127969016803890694155603114977270720967020899685224029923067478367545075107801403890394048836155201075153341600082963242900896895280330869776812187315487821564864138413888467607465178363623278254542601254826812816440354265179166840428588652120392408355629878851523546012576447642013258910088129953137940793403407200168371393035741683935672121369123873429216033154642110725424906809042,
  914913961592319315232691170201937758953786189274163244497711093889132470245694084640307430435832298586196754910987335818082906860163028790537821745345036473353941891258967334870015826866305832870324597937303937142706585459587296212515700865611088204113008804532485245033911278358786604515133019555010858011184461239986925479832150600116435747824550943167609386277572166725428651955350772047183352378314771192254389,
  1018706081792452927853087737325822633506802368554118451463007385601352888262753284323383124955755094591489416890842500682510134782464318577577950123040165795542153693675563736776825742143924869786561420271220694854065739094921398311439286751915775188555078962888991490865063831935728182084759046493413529997971529433206271585974107087894411625073225737360595570117023202220360197485980572011916420850409841890139864,
  1066909292954045406463783900347510376047630373112934772326621283006412288101579030787890931075814277538023108900995177889434067313053787567005650994695085162094516560536982957026835802856738091513063635253598152725058798634203541941079803930294146131276050725424216131601312677465032189376860433680307766601825741367944787594723606062566919497592288979147394954330517998609176931814076470323734147851792784999716071,
  603958996709536929237175688336335393535297479133149971623590287589917940326316901459537537074745459461190954130747802405299271725053611974384619551976621396973574501248711448519520203496680610968799560736911634938088904976700588997843534700851023743592936635381557603968392638576800752058580978237100337758252601641135191659949555281546148140005837537432685401158870429143451714944310056111063431344482268981297040,
  560412698169701518570518594053338732933538151050513453951025455211629472313591899682579112849586919241741261730937834045506916724141112250824384401408686794258639664072589784039229445000103817666252513339249570899329631239573715847906069749629869346112818413708088360305083071555591304232505663952914665533556937315339722075812185379196642348267469398501867535058292934357602489635519466356900153573239769362280753,
  628882794845828083961425376716964077412214181807635364897534588932001834448973497588190315269712921715420797235324053852583977253674398449306837178134477792976644440553384950961513368804405555892094316292748727719986600652858352096944538132690466648111638043604781073223151416963462757890240823186058435421891289547310159008787155167004950537038075857956982757325851169495677783166548801989608253035730892960342770,
  629661368753761746662160789797094185721215333196130395477019882771284480962755532859717456544556570273809048639600808315826000964069477201164792595073825204313272106548900264871588741519734065483697247239910586867891995535460608078480241310186554082864325636479281302612724413038209056027082201377984685854268601414945589789149212079066286398232122579606198552380857521875648372885065909648204035257956683006981917,
  609994515096992813303758651754929990295319893778214527659304607038750733077937617451574425148464033374347438353262116665298203321352001232737265991837635181671281270280044307920569037636200526972277956194190502271245539746730011031211394921882430206198564351996249424217898882711856738244596808924455516655908125563485106394108262696108297328968049824192753074858771919959206519128841108004396967562960108066023486,
  609679370164293211661555812361024813497501904538845372245489237497367564805582524551379843025908158934981861198021830386283953706500711872324884815086587148044075438606220222351580553159147394131271699483032570875655938347810180746319062770395951764598145578440799088144612334244133764194606458020521049346677915344236642607347779692825570380409186569162401742488998099374650952431990024544551916246830387157275873,
  1140830151479722969057961565684985702570978185545850546306255965286063195025980621060628221981548779659819528344344225142258895740596555200094005611386480414764783234910127356887365185297362383437357030358890095145217825182469948136191256810770591254759187556973417477571558049905515465111648766961922587129293755347278405042455065896869594775436518681341654474974793633013740103955438418486193593480536499015296979,
  1169504645591186574172958914664625480022311951978104979432744066984438693682728776439638202642035672102028085108268389270012348498351752339201769123849247700586446153656012177668927878699498613382647211341756990023110140950878658049525246940668725740870044779453524727413466897296259098933589893811149903995035032193010895381866172290354508762891756644563064101778184411085037914293904094898327665995086107712135504,
  1064869362397250876180462690036483741757750447269088923417568247135449409472262571168811082865405523355316366688915442312616058830444793182375993565943865144404364834305884403967553475004076305889059019883409657471241137696152111458936089581928792225164661357286407904651929911701038158303558783001020280070929655218663858584905222438604691827166127791365587860892954431596301713231945708843421172294413938407053134,
  1108336868174754290826366710873542830346879940589074594713586646814844566218223664273437413217336164194132508759425462637262460012298762498734490474327902941709658815904614977022944216698013075632789049785139336470497542194286017190715189528613523651234147018696252230200552175024320531015793724715242740391287360315788770767917990370198123594510269171940941407442042668365250689792195504445185103547256968865765507,
  609676237065257680604639163207698574344714432789145624442284335393866493300246428414787982774960532045327234749996875576759728557896843896584223448696731181331678418299430448610749775703382383189638717886664713669612705644049856476484162901330234130327949921376546042625480337832365658995817122631541678280305539012082330864928520025674400537632556417691402079138214377110003337185995024453722812987035720828154557,
  1064262383626129095594776768706411653833368460615790272623688959386411787105424700422398453198696167189065365511818109383856676953735632708622363761094843921112914586844578230901866687311280119128770667379574301557432677439166193437582410609137110437872208457237201032466513413245275617371685653547115187974081686501609699447194071358757658334007094097580929902740178460302584139128629042293835585322378741593106573,
  1094049194835570760890061456641198815139702735492322233697369707208260364704556825669245393261679442709147109037265117808318563057650074044106810311174055939581465514706300221848161390264210597178549141728956580265413737623925181015420577617814397456622230383437148874579395490400790609337336078485842436591651921647245063271057661927368733575431481166482515435250164110657755393562198015778133894158564325863753711,
  807055539705788985784209750134737733031909482235224610337619033825598553285180464875272482730208919608850231998046938232940768186292800695675091136829605947450668008920500182173147330530212503482562635886444866268752656568743814620280389663024028560477554744291671703512069571376842954027714786700603301342302179981471296529470897932267479685637613481920309175327679300741074200737883235531711264694823213397090000,
  807038576788313743625484585211860955608642228669675598295876750654244555801323380121842839821063690573666706977137321523428723188529976215332023748093299458938396722608697329596150878024851059358713783652535584452054488935544562713894856798509249789706967435167503950674949511484268526046838749602870468736744877880667092518445595415825532139702891649976594887689007786473484197933745666456747841604873481389532005,
  1214381928240886026064274959044330697271443177651427237709993823138461815298325825096104276879811322406882288807293458248280634113665371405798127912309616953639077538493259336472841437408057120965533440405708082111470362335281292846529181372633681457302816001698426995262656256910489587872658029664660921339865145402152334230687470679556117257495118483578898262698906168392122334938501560792395348019788374615491738,
  797357044756787708568657687442935713985389903738389957394670186698622014665636356570338529782702761686996902908478173036960051377588479208446931779780626276327470729798577255280630923561594125937597227264044815930701344521759428199802688420054555253899775996558735933047096157432369594860887043846599034556907099111829550882309965292258570189819342829774040660924950471529966473534474562681365473156625763601536735,
  1050050285713427286185720606562080910970905387403928484042473677750299211792916712111650259950642921551951596193198797124524703098586375060757764583650335246034819752531451011364589435203143564500667358675780664313103840062436524052893242399777043572705473297442939358870620779088775948652368387902707701366277728001474883505688032201190325867115296494910169083993104421572495597622006417154821084576645479687175000,
  1080538971068838992409557029336455065191831724690952232983034615915130676305890572734322104767142018041874194269808281842119751362928433339381306326555597675100006744971577207386517524759675873348937303775770402245253500517919013048302981973842595188115819003361769520001032357375975367463996966711732266378838385773438020427820312625599182334173265421185535287315063473073615656648592386333170091270706372776016744,
  622344551363582053587957618917742415983824619312775952828075362586261011704297669504800955900269969679910703343057490801519612718440084755663165853665645392658563444299106331966412536020582251417247261551481714596838953550913075023914885837069998031088246634833041280453550167784535011819684310975197247494008920406557266821738881690183401224079305024097984446506640949159215542164154696212409064285437674813290407,
  631582073006100018901345453918610265026784123260467871951855402224898176406160061739571211595548414624787207429225394086220558231173872221409320508131878411964504006298334949379061633178663490183923888966545877341616417352622614855641619368065030081722134867287912266209810476126496698796960019264785267713734072886453445228392298398958731881337495721231510437704133431612020846561245156392606913932846420503694603,
  814526460921652360796705571741098644087134203475489432252409765002339746883386982851619518330269147303242472055285226153286078969571097830866887189070771515932152497994178988615038170219522978457391185392579909262297493622658564889849371229897223071267343540179490449436478175040860937990891323779747124090245317590795302440920686796525230234176503984997259271170938074743437818874430372517599375730447206609797011,
  855604271081706422681570407254087750321301154958948086317381448821263575031384831889658207457604436542292275793134497559060989700664642586904440826500846872753461116593018925599613378045065720209548475906049171829640019874388040044323981906880662461644364819020861335897090366686284125328606423374415828610030816633604991358548444924187305216312777395276945432289714923649458942344204061294170751442706074717621738,
  1059783872060786605805729481341543666614554818598478738342083656552319320572373827847607512063077921389364520457370209446579339842710816902700001981181648848473594334499258188780971742930329444853809126204222783052522057820285161219354733003264286381983271282589431672620141023909728836802893350453639774974677713412563118509460914605479957383829544264562599207990075079196962468123107799739723391506688086558299884,
  580719879020522038646917038610296370502934070922762405366879109187993462916209184673951766183096733733165462226730868049622592056509413650830251825025719971155406229753587839550925235291069276308331255156436411573180919382447180111604311160108864949931189039822950918928878585459364487742192992469587150373877365995239969950249787358163450991666803723959460952436950462229191065357964567592775903604716663893842423,
  580446868383220521337590447737979533015807766976713083769300195134058138958783477248497913096482240200805319405016490342315664294848725326951368471843469132835058142896321740588977542746657907950137000342066370505891973350200512673937041129561211011666427327248842291977502385450153804986176101105469512079697469177942889440142832001933142789529720270152342215298534392485206900577195230075751445767393188388244627,
  815570605078388784277078290659137569632327883005172310729448739678651583857297447452427130020660441348096613856726928036974507057984920453725176043439509824549208823383958381015939895640022739160113962142256223563929551408345218608890468544330592383217233284821724883688310409014469763143176688942383873932306899941986102931207982119840294206263349883856433720028409177815609358342595198862033495890863478827869200,
  101446926333914181444881952873448201693322879662077485384488278830388621900402910674060806024563517105869593782759385376176361603896648963807627950866109480355734937325988909029093633023979354344865712952601748927417972771947505250868211452412507457846074010423558099149891011238531241838628656856322194813685638082449030728527510783727122651316298277469983660067]

private def model : ClippedChartReplay 64 846 47 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(3/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1228432841991/1250000000000:ℚ),(108107592483/1250000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/8:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9520360957623/10000000000000:ℚ),(105237425959/625000000000:ℚ),(42326582623/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2390379933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(2390379933/50000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(2390379933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2390379933/50000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 846 47 4 :=
  .split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269479591238822609181062651629220796474822232010604397967555539915993725998826569955306874658849634328951460798764978989573624717247916368360674864233402870331850916068527635972732642984762954574657483568755516631331042062568222654388401118019840 (-188283962530158459/50000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2709010838263599231310024791063818306113642654981285115028182369750751852749199702254334050279412042808861017634362348772310028816626032145667572366893398599066804428362160813272781857825020609234841701752461654691139240476012204644884606760968323 (-1560074912151454887/500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269877614397216416909680200749494752493352800619132570140179469146072039827174177982118301563983439450640346958128544149241626426431113200451282603089552730266748362354678032129195633777189931659506582328472438908278141454355571904572754501730564 (-1883068842732051273/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269190704722904284135356189515419909450557776271173365753252599126960011616363476529787710835888095370631601495331956635532541740126087393515081693724099264760550704461254575171355288195822485989972543619969248049542214311756970632780932580278532 (-14708385242813061/3906250000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3268314433857471324608190880582225572431913219519992853979636559897372299549919930554135397281228070835271653454330994941701660029809819098579779421435586477217554442933130057090003089523347979385168059003484382522081487455441302058431375743025410 (-1882168679392656879/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269878343711295211453252090886466814198403260101951478038963122735693617426504276287868215062536573172098426294496122558765993580394901235854776004026396106046753435593706248497658876146078359579094364561083356531614416889483302741612071739920514 (-470767311983224311/125000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268912940246685110307705907961840028050718123278742706571244968904693653511512767174366345235582476909773151444924191410337902393554667935826087134552841197437877279043349580626726865375050703388512125011081096558458926002868443058028555287171201 (-47062833586296525603/12500000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269396215011480190078620741976952443217444247738486134506422905757648819189413769686636071326027493895802592594243979430339486369440404627254561099665626834139378678159336134352848643962122994617451057942645808956201667196991469991137633225310473 (-1882791675254601453/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268318627413422860712290013564627865603212536476438343572407974322612008068478963867977946771349740004133528465287986629010931669015663796142576739586478394098820223129895559798718630193918009129680891197696535203981119079502298252458445496025348 (-117635691419294643/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254270631725365486984495636956500214989961261099093752349193987928813187892402155028082839470699923456655162137118519098054313906920900516179591837375902544475334668737735904682890584318769838514736893686358399651391144799125713250147637125398657 (-187408105867634793/50000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3268693234380507973228088790418748707103111000410832320649650483922633715305620148926399549883370410672208509301787404870615227162330839340025521680993791786309042561350100081807197031541133984172647174435089482242210314596597505735495670132801794 (-941193406167955287/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269878526039815104153387508766600842225894076549364671026903680928342328012715702696407786451739716877099823948350425836039751648967506592916907838423625055042110723670767221623249329442721833075518772056507475377790021461468612116507647208550530 (-1883069402631586479/500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3258952437405982572094664736245285851067727249614557946581311901157344113387605818105226886998816477980847137219523926811367271883165209775190204573272059890809173313593311949057046230471917061569265615023265958987417998829179256435461539120447745 (-375355443831328473/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258952437405982572094664736245285851067727249614557946581311901157344113387605818105226886998816477980847137219523926811367271883165209775190204573272059890682781393389751109295586166934275016954729478413649704370000127657188051652056902990201089 (-469194303775500969/125000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268616135463627382184249348260966780782949781773320303036145612821868243073472141032645084299538406342359107022148289688362559668846343980569584581838174179776168350433536562223309679217461466023147421292726477907768501687498187990066201002827904 (-117646399192049451/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268841519560845241434418362792241114201214169300853556885948549652248008877877954120489870299699572795355426362823839493122881362787029664997065182375508385806448560466561217049134456977723818733454856932785386441502007897795312920880013236928776 (-1882472216578588683/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250088927127214162359553756024999668735754958886197173412261930579968987597797762796327330696241901968751581452238502860735319798495126374281782459572764571715917198885345983932567553099146419309090801511946148073014262633271465826668251763208320 (-1871672903875278981/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250741012054273133720979204658950814575518125434483544277241973130637356071002682749505791908765548860461038880770471811308683467648252766769403304625156647697886103678289004949758534562773415600444166211137890078301555489549474005113710170767624 (-936024190327733013/250000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3258449940005829933967504671961269559815100043222269611772111519188493251878820860986614034945438305310564669802171217630162562741080307439269663445128343599983349277706626106139907468918120240772790938972660757371234496912440246153275453495738625 (-23456098154822096343/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250112916351013371097633461216954058793181100815271309512452361976590347352613492548885059999219471032356689581096376837369735713169701308835218615308064531634244246125079579692540572725940499045506758341224286409379485759688864881950977127514376 (-374337334138472307/100000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269432784903135681531476154044483914958225665653360365042640282401275252938935846948356916254621812080442185951452866586757174837678653363914824393791805945433150914016505444501051820044070705137804525132005969479329387323177820601416418076737666 (-376562536749334389/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263792009349959131186172811272876401432594400403657756010330869801774092295454279648332467831842668192302345417549865021165126990447394392769860066688555388132896654101274154768434563771138062585592095181085855707250675946101688949055660597248130 (-939782161504891293/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245165041266365438716733393491564728014753817560469055596851812637120294419932302176000130136668974847932181556896816177583210246713807982525248682388949617555191915077439755193094700121250220408317168261664742064426093241518370614545036157005954 (-233604662973093996609/62500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269757355715042305612303236330806506210050594501868635973254651041770211842060818106896590452564330086788681365267422929092991591341007479068681938918265007518505602498523036850183361722818831320742773315792379558404241466408950468552622106730764 (-1882999576176630507/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247527810505566781762715603998229868460950239775484750177889448509482241075168041018705921006639818860439215045369045497792866731613536809832362105359230147852830544862367191742681174095637977041893706823028156610519562014276679811055104714531084 (-58443686729946658173/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265825545376535946482650219620397089859874745562766311880683326547087600349149319734797783537353518699890819989762684357975873689848812181881857780756920647390333396417396303990967878027511079361873759241111700037309111357804360074352401965809934 (-1880735339100493767/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3225085227444346242279933741677548395048245909867379295354062412824714717087110141173468029683001582746594083908076598797619395730873562749408852870644973158426702070162169741965473076582651328298435066969629192523471623108966078630578977476202626 (-1857273669536906841/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3241647168761325492969389831706798994592345649116653732663223433237600983736557973702703427402443221779392780230443698176140919343368260705974086147962103509719206223305708255417506254288426490522958038683269672123813578046551549763367410141511810 (-1866811457057820837/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269152493874572248355770557307815858518498182872899413694297267146016281122646997799195065398453632729196085788533315226934046982527299420156201955699835258342901539761515774891175291598773385987678807725114348763301658635341913902440850581782796 (-470662818747127581/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264372491262658708392331931326564880506047078209721312835768943253113793510208368305319507744505813067669089550431676888469634833858097643675623858812100471378358749191809307023006994551476164773628300675190078050699704376910101226539883760373889 (-93994926923168541/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242960481088357453295103827844419876944984184951236461388755697116069505428456566603699965674218017242997998326922895488942985254076598324969949779112347825080755802526965648486883398597727713182556245663519032563690982648587296761483255709860111 (-9337838632973388723/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257990055385412182512074644257893603922277126948435292204991036803261749011993162883848962259452748092314943971600952558913098169672037460287678283131797378445466003397212741833217381815268185291458888382177125465499365326981673827025553029234959 (-1876223070491215761/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265792674149136406102853596640194376075030986143910701696632937268287344909411211926284921420736268567484084611074020026193131082717936798544206341463850958100114529622590494883259876905816514468389572781276530342797104349271052113293294480953474 (-94035821550276046107/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3242632393940714825534199884096089721770248419030722671658313463364708984216515939653113238429848800774331001880251204462799524195919642588208066619324797348198135799527545785041042507298304249614056065274332194800915366345096836216863458429243521 (-116711172486645789/31250000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269677886527407164487236580715977446889868171648410711594502431760679791660520484623761913245657099958566058298710930636984681992420004307025894901269331668831617943940756273914504232104168691589955223505719479377401472766666629353518072424464655 (-941476924318017249/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250051159076715465424577265966396899767854203343369175019196802709479806595854375633659884469490504117840738767184702607897253892873835299376501817082878338077122834612095056953615225341745228724878461561221966840910289353799255916544206619705615 (-1871651170806071529/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247471392852200601661032657167949071709115347957341964370769597118442205406834534681328582937283721704281147583136574458404179353769164535845228760539668974769213497198305635818862904484303472248018189182939364038357700894689964381979767685939471 (-467541370356554697/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231706357400745126410427229141578111576974851778245994758792811388512226428050361685638550684320981285139941626772283387293306306043576894451088345242011647344498206437794712790594759653939572791175951308528113163613752379609646503986447454118018 (-1861086663628142421/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3168939738464625383532788431476795547304629588802926685101137186113652832997676817406287684547465824688172102765260764580186228389828684137154654789293159716998655920814282632959695875697753898949014925326899975757599730609925582075897021080699153 (-933534923117220819/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269735398151890350358023676267979885019866645245893367317000793823029911157949952528559121893851744891462508112616071318906878624237432014356528265367675698439326604551665109275646983469300767385571144740491829739331653011303786320877078223683855 (-941493495608644923/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247044613881565391980433146850034668796132769598816818215439897004255323088534267361492704654501339051333920252440963948033510888410264404521259577979984436030280354534839465609017179005024981771912021507428576650859528482512225759390177412677903 (-186991970784589170009/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260055655184516097973467220784496924007021746716914037550869717201980226680275502308360165805550238777943365793275040159156601193384195116416955376846949019419832519236699046970061650374384013699104181202056409917470907228630651732936367275933967 (-1877412547333212663/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254425975624106111128266790704648736992478670229814559140751402655427775184519034253157719360337635474846619149105468123369807954813632856654935091023006891829427699101347194218337701778152736239830835671654708025823922051112432376855821320732802 (-58567828460231907/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3170003443048257863352929190022977177627680746924091458439562621316102105934363722697216673954854998403605505564839835286867056752085374002909450740660566516794309346635425725066661697562048679932763004267417089140398521626593470204007227911471377 (-376594502915749611/100000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3268741733766734638451412875150794578303276460641928423297796042617839426212332696574647479546981903340452545037656455816598451584500430526061893165119424129274709254231903902130551691776140285032639267163532984812454340782622058327691338580918545 (-1882414741333438887/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2746518549683205698282761797705979800068206987214629214467836659399185809343895417241128427864964596710584486627836401548724219300990667258870963271177987475235048300926529799285195769754959777737995577119135891799998145553920190714417101414498575 (-470104754121489429/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2474335904811021651809233776563486652336520210655743197196747762664155146242606908631411952222489598115401141527902216960953892614082329243458592281917146108620589116850290854189072034908895897741324154797027552884041885918448750488585686774350095 (-372011434501355343/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2075725466255337654824578959618299050476566285714920734385273120843778402480952523309860354792666963420377216188570674542536385694101876223410015314011570489044434929171232310289977130418250624156619275315654239410595398368714357283424535217508482 (-917623099388829537/250000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3268898275824318657601047882370380812892464161419571822666133404645209911671585193223637135772213953154465032734120383767200635387681480313574935555581600550835723482214964407095100520422631030205470914215743078799433378244410999475199939078365312 (-470626221419007483/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250369322343502641527528220595628058030960185458609619698728417175670177012154694015892212495788332982907457786702947796060887736570910313791311001871897155239123688017034549922183031473814013756004702588607177680235572459744827583515520150610048 (-1871834341567126803/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251474155031781945329092749231088077613922302865718533027541949732556436773202189289610960833085564539658365123069281154966593408873861111289780382047537865606487256987901859630020920616930678974450182266067833153358461188909593514634066682519827 (-9362353024071484239/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240761234484350592424668208884023946308539345114504231615984188004076929153700682871006859140998714138164836751259836877451124213417415906801163503425006813640095908420506639184535952705263837049596111655713346532381334655709310195609571371680021 (-233287656909507921/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3237098697322434351765010809659883691582172057665079861415728393159693273444987205337860148889681459856405540189863861839612840974044061474551320974933577313126132438110687884909953407547871876401522100934025390712786988046735430413112783994257685 (-116512002280915869/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3113139840170433573282955651400457231593741904826733623068345669664981265308301776850490994929590775547312035951314848959504341136162152354856162713362758462467858096794945121286041176911437053979687368137271521165086756951825956365306828314824833 (-375347418528558789051/100000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3249444421857186206888972082723758887250590851005122349085820793101562936338989154021804014170785771787555454179667781121688538963862703319713276238742168402775994309990447442399714941244900631200878421062395224972807133756234776709852055214129430 (-93565084736574819021/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3043753784328454194119311022542836261135743517120301321764073570896718477586463421368899997579686771671197570613489804910946362204567781636337715655543615321495565730446102094850815431752178686461961321943413142349943651465357044596212603197227286 (-1872739536224184489/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3231493293502069065961764672192095012913630049147879303457591383676088086170119996215461586435796794266327496638801988243172188070431662222036814443297422302308897987923229743255947539093167815131701731863399944049963011305293013447525974558015774 (-18750765326985297/5000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3222140882321328082716432380995217271324247293468931186722945975246536144656192910164422958368925238032649336249862042060433265444272683035538765655274722860391123000451622585977156003505600807182819892865567967384889926990320926248400891859693855 (-1869792499609741560699/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705251574147925302058595308965336709245427086337672014558471614057240337954312014132611578294821306154695540323529414896809566217397826879871714589160333417284314315296364134403407479481685812528185956584975090704357535854900712443095298888929570 (-1879503539714937434229/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2495194652115913245695922929080133624460867337163056397942798059991864182336654978205480439307178494553253506567987257379296408869185176156823864256245797251851475815309010228939940076587446923350993732885137259588320697028463129256612088045060225 (-937298525555811340041/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2160004766755535558292821793261463189375816464706921716163288684461193635324912664246173290236979349160848840991491626291986883713659696568041551876198546775964176029528776604313741115411148305145335360036429830886022186927096620753751805730840868 (-470729983009689948801/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2473676709071696171071404764791162328609397154800650757630207969364304985932077148190507373436131058266461390725030226848473876298487271463347104679227855250021976820731927807704442000174353784142222312463133742352113936726036639912531482090832152 (-373310616759490083/100000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2930292856352286638205644264074349334108194003313155728873034000582293349535251846293174339168962883826475355817188098662462459227307199613274919494034481180389652107593548069433760059072322219789282440242930438891359991557320132111989622152528158 (-1862243795532764463/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2444334502263779029119713700262302224202485596648310989953139846536521623165775673775566832367583687821255139620832693331923210247434734971597950175913143161760258444986530809701789649917285988034984054128808970307113434790144266865805887176343844 (-1881403645319715987/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2269682247714328386826730790869251927636444473483268059531391790903784241579063713998595683968383065129213227902469191734160346497300059391381441691731770375139583699072503592587443552648257157645942179060474921727329770674126723729923783276790040 (-1863658136411794113/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1742176537571801994558626809252504198959705630170621099984358757997880089050093195807221309923902132097665720080678365899487394385001987446090693157325568267826165459338417572396125980512135736319003494359688372816238194105452086322882781718151448 (-459420720796836303/125000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3268339803568633970936902210792730676830271083452197870532411015411961914918585882662932816181490036587643781911687552259185317770008495962727199528728807535172454374969461910839223564009452468057357769681743319979547248849226193412385044613202194 (-1882183326208033233/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257208777678715764879203934907601680389806407738538477151653647265822965798794129575853799806309387382324003330347582406948718236863110023906904270192758440935023504732186199381941436139324206242889203886702844921952693474538580389122180441501970 (-93788654223928206507/25000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254952149684882284884152570942627889399909556610171702988981708113294230311908442197523960342438887814341743663639119904296151236760025061467495613088837776087301372757290116199272203254486908395345308643949147025765077017087560130629682951196801 (-9372367837794078957/2500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2213773343012317719212318155101448713158476291020684206007746761941505711586859676240910552769686912977534064347447621748068691607726681830375718035417694334671206959468620452631956785898904276904539067482979018351082931940703828237811799736353043 (-941113780122494259573/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2944215774675865277182020483793771052085147237561070788702782515250252626413872299316842565762372341906627733351332639002450154481717148278080271963500635884058450044699084721984636905866174413096141718416813961275993420865959950932106264493064468 (-375864722937341913/100000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3246969911282371476756341358824351981666597696099816776687329790736480865018747803955040685065982967251432889654955538735119231444156803311971561160610338944890684159734205091917407380493326634589788023142687999199016694135125746430573245622775939 (-29416422908242389/7812500000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2920845009214974440547765277923812745685978435859099769866374001818417119454251873009312158053029339896327460998854416223702046598775467439360114896340127629127349012354298019688398802579388479059175089114890473198131259004838482147014103231008899 (-372155583028890614511/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665146645059780669485995892303961876440985953155248737326690164967548367531352009032365857727380242022440172026867839445818920456175847498265555702641307657850725720686592077995743632052883127015649294791413295780867836688146270704945089684078888 (-932289364548927722349/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2897321843158588838230803837024667591356657958065757783294097507266973288636990783549199004090953585608605012914389248265732825899008878091274897544329320030638156955979158408679937475812365407228197350651149401712346845668689187110062830666023201 (-941055122802571077/250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3058868427903390528871313692899038886694871950709352285450437094517152429663050433840115953641860501400663900233515989773392544782585054392692363779133393751054064109929046974686461376861002713730678088767757189434621633841402691906875017944314156 (-930599641325854867791/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2194607776481681025689567828424289020312709333313505458388592731990193611332714117550325875022947588522351995608063282057162152270437427549620373132198809399287319626143578547604705991528528070520199284662864047511419997705001641218063834244088108 (-1875501119503096081521/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2909452263758565863260675272836119761821702048777520888074001086717165145422177311740797490185882557033664660774776398271867156120968796419411996749274571276726533832712258333832970745895528364824467135737146595931506881100137947442380761303253292 (-187739150592711003849/50000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2828498401034383979972828736109088344812455089849181678097307094782851455351852865036492498610448800326606373045904137883008671015708732500406258010284319026161460065385010754353892779080585981523560530807967644824729436569313624431195130260123942 (-1872786715800026665233/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1398287732492035914711185917457379606541233468102937955594566559401686373147374751325481868028770656410661457363881184407974693539296959554837336338720238862104830394755997734249139791230873307065489176793734963857239100912363111774540242170630445 (-1872098407022647505043/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2586191065514639684470099620280848307318672421109985168965758330727771352100804596856416025749246518269679267342128453619901614038082825536879879947511388296131934599957591455889823024123711841177501277128210549510081935983799881303650933365891201 (-116938906502438596407/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1628103246238927284268950273670477804506952220890807281105985015309495533073580320822612280386428069024628752067091801880161601000764061501677812457631842321081473754123186599985774142082187839846780209686883127179443815224704731802663806654275885 (-932558386085734293951/250000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2786802525377644806152784518000427788929214917864565701143097986109601961105119735587118452567357929943540314847241093925710343526306356210972032718075491680578843533836062923790134662102099608354741767580066654283770276401370324248687812567883904 (-468465460288724781/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2585648039089261960037169564943820221376594361048401665711524024058547820994653772203340251351013188612232061171313919959959925290418911183393798637789056266143645273472331526051972401277039472998912279505767748889632250989462717665180750998044966 (-939620572953510747/250000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250703660754676815088963246212871934411399821606665435452123120720180887757416177778621437619119211408715199777932753533305553944593319157516090992256322181852320729779331097482785234664861856455907687634431485917674756488408064382954335211782430 (-470132500441896963/125000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255446286020062377511114054991510902337528841086570198168148985842943021356525801471901190547108328704766186124797143029506702815687755829561037435870856396042737167557202580427423202086078070518105282875374872011562359093159636510020432927305857 (-937379036029862764233/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1245169856600501768757548793220933059331643367797729220588468478966627148375118189399046295388791274653055853043083970128437488594149290013542204763353811336125533730080567595874691538154639125825116319008754325032391548289800170707858760991568164 (-941496922378900728243/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3066412192263076112793941980567296692335896055054664716147248090243824923536818058537685808811785804350711069169199552041893713646555278581279271506120552256971793913481489183350057272899555284841074379979634575160191271918004915450630717928505473 (-117398909509263084153/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1549791844703087583482284510104401035947625634064231030872247328264343538742323742123342649644497461081605981238831698096495431562095787540136094706399423433102125317603705236728938651686508398448492953005140507406596125212449374223013365673550116 (-1881840329731320257571/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2611480473987797886868549344795794078565420282550667994380251946154912534040706300820961225718500165728635820169241243378572172141890853465064727316500499177189085886906774001550313149657637207961520236425962178349140530040056039681945344771735854 (-234971515151634618309/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1805914837282993657250418701394467335531386105226407349806435199629141494253419738787959812815409597557474325162307506879333988977067892193353943788457084757301689321722838478495171102557605316575488983839095099464133176608087145140388572854341934 (-1882084568005187694801/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2495359008252911253110116341536973354801026736878529831062393270867473620418613385474260605499076370268771006746268453782534990102891501038436098485933249460106296237589731691115176225963040227916301697744156090502186195221668311370069775617290527 (-467873688176752163049/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1075329824717080477545636642394490267476755036461667368060484004346414641175774235437790084950407535346830103341493842481272701919906425480760258203006800011149834881345162193340832873932373880838181485080203022555232209290494093475930722719396127 (-1875524372424596282613/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1170798860890523593099608013145550293436274481584951123222118096204715852277306671228368821628174295982306189928696405682591237396506672625910048106248107072262005654545383264045495348985093765429525454873889487909176247274402639315800267814781215 (-58839748532815489977/15625000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2653161711269102503527302491634950285944330875944488655821677184283315840076718995561176784780219818960236256890612657866454211335316706039022388476669122801836092373219391000991307737644779486548755319647355107002249257458427077004691566273913134 (-467599420529699991867/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2119296173985765146863704775154505326436579733288381453308373783308353654889554953842445138525830755369801634547249082539332773929031181541536019662541065605870298061500131559872556930867121116195468839007755357799888144981518462976801055751176494 (-467778776033631046359/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2393061925300198831809756726068025072025669677713679630150458082252455776924790033339910806366486287106525595770237241623057411558869621894425416444820656462170178691411050599891957809263218167289607644072003041603564179474655526103633092721672494 (-29132211899182756293/7812500000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2456919858567212586842954622413765016784087700861785166830018086091470553168239245443974945617125979778239190428707065235799196851214470719554694017324725645871092951288809745671329072778870502064584631335221552557377601765502434127854535964520736 (-234232747598002509489/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1402974408948821268435207206045170415114685367094328644638946861371101768888631017174659898866095150111586648377564202484726099109255707958392696758105712075115812777395393999271216069574798833025615706986689528204522753305286825710379743033241887 (-1870850755895007632517/500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1610429517702990702000918366409264644012806821301046976166854234763434244645216093789313991585876886404473769554755145546064422438902649447902768676559387616131731003593561160200627588466098770185065020185673509530247593541696062913169322028372253 (-37522262731177262457/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 788723535312498721752551681394935709657408405566302584737201609401714435187672113552635322244075302996700227549717359243289094097117552209365982834106024157646050663882593597526203424394372290892426385505765448646461610693488785757954248784556317 (-467920578952898747763/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 639976855444894312786244572147755553183277684073062736324429395835138760221355298517017219640077962528563940252313461956378605184218186819948740028738808731328353009750547987342544561726112584101343303409144492892872327278969223668261836314820893 (-1874123166590558713659/500000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3247650934350192154742420991965784617319684444273264566727177114730407535677382846028365176433355263114545949100034037066686454818038083494905698124854430343251076549091604539758231399510668271726934065821034716290184660608132574951414361102348417 (-935134449611445723/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3088628167021304466654892268537182480549482730707131287286270685056871740244342925302232590023858595635829362424866226920992289346376858964555407973167396814497216366124407824529550252096631535939111839376707712078929706102537324188674234628604199 (-1875469157584117947/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1678708318492071696844276514212093289298393233306853927760836845925139719908223237317439382819034256317028766595267684343518030195427913892815308762345838615780538982064353473646825180577937603742005584567965850198230338246425559122716552545075476 (-468618940065785054163/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574595972797733266434011349893469191848204263776347142061779123707812797339338615001532530088862418817683532520316426074810475313894176443672033776114908575819530974917038471950048877760684952764440565176200313821178793739271206909698809127665940 (-1871860570731504045543/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2264579315247184511084322684329645719050272994083685897517857121899173330878350598372728342856093971074833100146947730883004248600223827769965071134641303941156660288527266050534017794564741384737007904967891536670489903583938475616205932029833346 (-941427483754117628241/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3040246591065279052347064261542490711794666729165963603786629844029397561514867075157634219462989027458361514609057814253585351089670757212038574228178611838574816014885377083228063720233138569447185271274497541830390153017773699479937514519560478 (-930163353123698469/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2587926650693179055961123307112601925779083716921350355256586620298460087271176280848007720381498217280976233984233819183027066063574040275367045956061141141355981758548235593291688588654434528037974619478576177066517968704614453161376907052089636 (-941459765210801181/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2521045840805041444823947720060726119686682340385190274938901632762137090045487078957121515109214284588093323016865067343325139380655486181425450960126368241236111462940742360762983884459278414513750700881937198661914016236572806001774352679207192 (-14641434370697481/3906250000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1771860532213266525320356130995557065052062590037839725429749093221302050297965682788278177603658052171855793751037257916511674662918924347593424682104196555496644693783710419798424034005604938127613693586480363425032802095180692260509604850336024 (-940317056874587920821/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2707306561496577082740723953233703892693179063484669559088251675017486582105693897619396479783888329047067916066234965421098542321103231162542652600179993190905861580551502425501753603153522405634377843805708176801194167658038819100982142814081301 (-234994927234391493/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2650336140153169594224383680551770195219335405969440662929418882662423108301273392742377426721871909036646587535960062470894536266961702024505864729043303406831718804767649665013115258260444479924323652257309513521766503299623226211047119200878869 (-18723818271887161713/5000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2547479517020585489262590949222084334981159864862619012058687793915382458533284698185398094436370694519338772426308521592575571609336636566958372823883865368953453535303565659076492685774697263492851268180207766070373997312235387653264438715117697 (-47045836006308558969/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2430782700618480220264540957462583544863272351772234057330638655233254420759003364845772285755135935744935231539052089561454721862496985620619377518218623637452079605815635490305186445804570503458802943496084721238006875760648022006484521019408667 (-1882713589374704139/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2388027339980991738796423259219439012856320520638292285555046210908582042686762272305292471280889907406084715690051439248396378183302587154971185038386382312192462150427408858853928236105883617269539255059324120444983127125519209810212556780765461 (-75057919291838871/20000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2206442434175856332213140827016283907405944582350116666221083491982948747589702603011715436971525875869593187963452631605717204444303838132642165406493326259889177587818421083607524421890942642300622126356752291862129115429024214098463248827785346 (-1869569486900791149/500000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1930007601709211241070448312975230312167891348126792378385367214788859036676695732810971777887630294938352149052981757246331570176323539583948235062022419257196629229180727736729466760679053342373586556375641292080930763051155553239207336480768280 (-941314359132505263/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1735945460412794477699017514679621641720967205977237831826491170071703118225829207439389201566217616230741719523186719999028666756807052928212155043528132727416726872751328435444543256306369620195296536490186479945659711553911339009417367653351704 (-909095814367333497/250000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤846) (j : Fin n) :
    Fin 846 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[828661938060802508034961, 277424984786554524371501, 433916117628920475724329, 282988011207512351759874, 869344540619907976651532, 845952535994029731583507, 456652341904680614478858, 839423832207530119857735, 840115042949395844890435, 358070096078957994356871, 584265022149953538729532, 850319694583490280162756, 853679001528651414086972, 282681352129324762266648, 425598077383910747485415, 874902685035216873521313, 278807680060176609783175, 878109896470541381422232, 509814850184420713369599, 825889216411026060225438, 935872867702744650177779, 1037520677837309751322057, 786636470796195575670346, 823628731828940264201824, 872990636851700840934757, 273715189862088774925700, 853495110510814001765060, 278162512414804429316227, 861416909047385051188967, 844723899701533616467530, 855424833167589774586113, 770593515321620486649406, 282330683509452144821095, 433694144503183960150960, 884010278717571307686316, 433151514836287097858946, 280083495445705979946584, 435684411301176105985968, 282715200903191343916280, 481015212882240450977535, 905593885528549503601142, 241127809482309732063732, 481425815075933259599760, 907381634450762414287618, 242265797057915537132773, 829572261888086007059505, 827941418424800373186243, 243450946303464497878918, 826230843192470959516386, 284454256856472170952913, 282761155659669297228234, 869870489092851535232890, 868439081088646581023399, 306878778405513552536985, 854744391147828920450896, 840730396117759122386630, 433287775405694155853825, 438750803876058628211097, 435249183438439900458286, 285677398756082864277707, 874709804795813607613568, 853083393478112332083186, 872186996479066642021628, 847553313438179556242806, 838833191672735720679395, 282122761623992423716646, 849018154211679825963459, 862917198246715820941652, 839066784258280071075736, 869964614284237096177476, 439468894030944135691636, 281488925092332489149262, 861398551611567173372898, 284655063672983718876919, 433551884664237501639688, 867214101782298665687356, 352838769394121312765448, 900539369644361422760001, 851048809203706440181086, 898180728616897106027347, 280139087870360645428343, 426217358323655901903664, 890602629557007930531305, 864645322909505163960543, 851862465485798194118881, 825052395348385880947398, 434007955274006751945245, 831936198962182354308277, 434733737464933808757626, 283174099686214193383313, 243524643214056231358590, 826126936155860733913646, 830206386726294948378380, 829887495864419705513577, 797320036229988945458008, 834397649502429364147706, 823547689335552093113805, 271055022183174441514996, 426844654704195658359248, 264028308004313349242146, 432353259653562612515795, 806670463841462139554181, 807239866941052976809478, 254300892931226134075350, 408769621726623412314201, 910666832112103159609889, 911011715647737958163177, 394714409736079179611734, 916733162920233074585708, 238706710874508382531439, 900807696115270321715632, 923964104253948696352106, 415488992001134898786795, 940264090157758873089864, 226818811163213101847911, 389716080598042378457739, 375018636181346745456724, 856222381077763055775042, 858147763848854156158363, 379520074158161088053126, 866846390499742771138945, 868267046027817449792242, 866580281891500938212495, 230161113711905002915948, 226535121569875001202118, 928754585660341535638747, 225827497376985021626412, 323165414808414361326978, 946050372266231924800703, 886612725326825593814251, 207062745785744114853714, 875592399136890353173592, 233515070350113218732927, 434893110420894352594753, 353897601335081614774447, 353420868148357817034642, 777957961977753619222932, 722322515293846397463211, 760914743239198778244393, 261938096503419874948888, 158229728409823005860821, 375979831775403902354100, 827997636943739176840920, 249094065340884369215395, 775068655882898636596828, 752537429474542004754210, 763802793530899017200320, 767835621663630007110686, 1008181290600263846295916, 141887120205290775257370, 536251718138933729929269, 1065862007214718670287850, 533049352683080392525382, 812255038732932869840963, 147064044239015219902882, 747673131934443095296014, 1157064331557142530267552, 396569440941828631708672, 493191414899072681954787, 956926615588898000167242, 812743373491789136263805, 810625474744193543241801, 1021234739456206116528106, 1002548332072654879343672, 529336746803728844295329, 159647047739056071220082, 469884049636405799896567, 976741336634809711103224, 204936163841995097656237, 422649823033213253820987, 720805144161889825462298, 450966962482935382296969, 178401026635184179139265, 169484440239266661957589, 653258027169209646017324, 163346320993521324805687, 600611507103458154730938, 1168442011309766586484505, 640501761299251074309514, 164081434760317609716623, 593426842593431209748477, 1141620247435991252265996, 612498397146833722139630, 156035411681390318784597, 511524596693247888046170, 184253183171791177309720, 794100970488032626920537, 949004139457907467114768, 681618454382811438713928, 195822624191881154480511, 859544578577975407183592, 642815514946896785879064, 1265979509364565867857959, 144878429398641124753799, 863093509128320557249892, 979363606643308152842557, 607961346252689066064001, 123539742160081975909610, 631109631981910773440953, 946662357527436342240239, 757515024611678283363039, 472713854486269076552706, 173067286824124426170557, 179605774699093058890351, 177160824417046438064238, 64864233391678224295514, 1025188647885301144573113, 1082870895985428735675268, 57926857156878372929239, 566994496659308911188998, 758840907006555051244736, 830244722060263000148589, 794580860684764136306883, 1143071704323660098833239, 97874447709335975700184, 298580985340846566917126, 1038736088333242105600901, 99957271985972638243021, 1091142516655885979971198, 255885095358555405269549, 1160070036421140099297561, 1031562952895262038863131, 160462718773200082201698, 128050007138634566106604, 1150264814389180954916873, 1084694316878579930141333, 343846682724659859724359, 1082750293009443859356495, 99112448993266979375526, 1246648262255552853635556, 33009767116846608448032, 180728952188647391214100, 1330821076589170314702360, 41144205845331455633341, 1201018760827008208982492, 254336270601061418133330, 1141945080372933829804561, 1168335871209764105335103, 773840536907858810973400, 264303385793618024596262, 73732054604607586350520, 55116047421931374515295, 1033669470337288476446065, 66380398041609927235961, 1137361788521479302288991, 52335705538539786268992, 298978094031341454503132, 1127937700180784602803906, 520746292284073598763448, 1343277657459144318350000, 34326404721116822484221, 18071797602569308942507, 873149862661514910711220, 602723461379200332498483, 879152728993331363422315, 1651933008500958953878816, 948847301990942378435301, 734610941979398917792, 179359196085840065505862, 773908474791130844980186, 780451592893516682490576, 158769711539572651883778, 343836215753368633833574, 637602071823863097026348, 633592336816199314959391, 617630877150318351894274, 743258291269348764387270, 678155985268482214218803, 534813300504496676736704, 329490034834071378835478, 185321998312331996333681, 561250187378603826396749, 127795106772862225896507, 700398813069017352950773, 122722539602413785537869, 696197063009780852556969, 174942533865695180980159, 349657226236502046694959, 585215263915296644217638, 604320056071799133401722, 611941173443262756626422, 943707810875277394242956, 639058787707940390558077, 388919229469137454299711, 651854793114817502303641, 97596904460650494011695, 737787732870134160761961, 722295764563892771296675, 181007006559563695649440, 67791936189066116864160, 302967617347018547594525, 551093119808171078186043, 219217601255357503016430, 438738964405563778775589, 929380923821952587959534, 168354985668037800624735, 32765388083973386412811, 871515061344665023063100, 936977325373608151328019, 39221225644792242342110, 872082622905837842403080, 152629298498062763863789, 975102620119446071836185, 22605591105611827452715, 731499662609453246432975, 75887082528922928215967, 162073005104694525572249, 803467689069576768684049, 195238557743508193104142, 893104590905035855674644, 41869791896821041568278, 901265491621348801277354, 49714738553598283969540, 931510315688355775459187, 827480413626913316874284, 836063733349456121657889, 304188792768574512169325, 867269980102731843928326, 750887598168806968633654, 937853515537407867351038, 28223614315066949200633, 237212538632615568336035, 864941709018143865270540, 32799776305317217564643, 23943844243865203809552, 1282119779924935114744191, 928802084945583866409485, 14453320367925445160429, 1022865077590249959087625, 1678444279611249787932, 859478362384593920210671, 219299795227092962230821, 889741200714498932498336, 134055070327191526782009, 84345271998281196252779, 73456199843978654800273, 63289288251863511942063, 454362951922606078891036, 306053861118664863355327, 740192755744599363410918, 584382969992270875597193, 667416827090442980848277, 621512907916959920107792, 52910851390505905377542, 609944961867079058085336, 1037135403543138885267571, 512520989145146627580894, 438951192413128293776844, 1419387571871236334040304, 6819552909669298282612, 408757766210265484954873, 804712176650206165389840, 412506704029756562103488, 94423103827401344542451, 410617479920841537136394, 824281560193639917356988, 456230534984866128787267, 380982173107980900906996, 72980438497709417281645, 586992854886119918501231, 334144179341250728981707, 502594785757484231689691, 999744069860621958359944, 517162904511659844237264, 312925865175736819101854, 56079544142077730487984, 56152269240516456314883, 629435427719823046153230, 783811385984478924714294, 38597510881311993702862, 643768184031693857373239, 507983343848336918461173, 1123389907232419670176369, 1152863534766128108485991, 296675893438950552979047, 285161108078185317776555, 107127655120050418090483, 1075626894730212069643903, 123966055169764105375023, 255280462877587397475331, 1004987970796559106735877, 1196941075287340516343918, 129947304143307902897836, 973681397157208577863862, 506624175884739550176504, 60628277531580993729371, 1152206750904604678820945, 1483412022719603535784318, 1002843605429891676095688, 1066104786636737387314804, 331648470014243041563772, 16863161747170576208437, 1256858026887457271671268, 154848372744077079419606, 1192004700195559847341277, 49259390947368930853204, 1245350969947875985595045, 1195597615030336291921141, 254204717755274603989947, 1149079069607602926438698, 1157169411669569490178660, 230837374861398004885108, 275538231023108611903549, 68329000668361735100009, 252487114846568197105448, 878174768429135915674162, 12656780346982183323073, 452752750002462688335418, 1013618755361543879323545, 61101299407707682097066, 861020358096094374742704, 627606768217917345540424, 6919990953983258617229, 37667073332376475047516, 760125833908122948370840, 4483901452096292083236, 1337405806869033846543817, 941186881238232717757427, 719081995822441118380256, 1476039915366544985263, 882017611128842247390401, 984602590791923895909987, 249907251425868484961318, 201529441341005500338261, 426184266967326321978000, 717434435302714213140346, 71603802494570666051306, 187778511387890669785078, 671174677711426690320611, 746703455368305413506319, 88065558908303058325511, 50371366982129303637143, 3957065740656022954, 474290383589111709834985, 1042297497497709044259214, 792954611730680119150977, 742559188731235885968506, 1016012838391391285411955, 4263314141477547026, 413679842029096980316980, 1046236075316308007105114, 949568765611260245966853, 1041827357578773971888929, 606456387248925318024147, 447983508467235364362461, 1077579674938950031522989, 15683635306313664340967, 7297626860183866513212, 1104633693289528521351597, 609468649238434579431833, 527734317126611381490117, 228064266399119655, 449670953335732439940386, 1087450461409632398357232, 1101645266886638668442577, 454144737660935124065879, 777557021461579256630911, 1003395061644843085993203, 395845281659513811480881, 19990413877214899295, 283685027261731306213, 507722351359894089703851, 1024711571249915776582474, 7880788424476176185530, 11351334265097643867752, 854667827608117210957531, 484717153741587413270778, 526185025093097120391447, 390488110666073669737384, 66527238731027126671536, 472479780027868302992975, 963600553214880761241776, 455597402235338568869734, 675599904020151992617856, 672669375533776340483858, 475178635079628954084, 427053552365580122188999, 606236201502208268646887, 1084399651277656934264108, 1254679320081533013929, 847698525206349250813142, 328974158859131915233098, 14001072479021539994385, 17302607429095508952378, 864112272499146874229867, 30622597607497254510426, 44300082104936471136625, 834095030490791374720845, 836852782944215112717111, 910197769363444926953051, 542908020806066665086955, 1549465687195344854452847, 1501384715756163693823314, 1414807426416464102499577, 5066717519245750383101, 1389600868592583459220, 88138457827781970698041, 98224125873637913797313, 1381214971426548510930211, 1445873923308549380248731, 49399287164008415930465, 1293402543335207534162669, 12592953994277366400866, 1528081245377786471699854, 20109848428360812906, 152630834099408447014240, 1285301681777314785764839, 1398103361926315278878393, 1344598055831234936102834, 1402159898120955547141296, 1435085460070128719670190, 1435430816569746378853578, 1456465274732304825879375, 1368889120939342952875150, 1440566018944723003810030, 1433755006792575999912108, 394289144461332549661, 74244531321476644007378, 62606922542922900272678, 6816308180778834389, 54889716494443073483312, 1557819558340544724581294, 1602394493648208018486253, 1714796737041108518295318, 1634965713908472127913348, 1706577632322716181144461, 1555696397955025758698666, 1551866806941207926479837, 71775897187687271104, 1660761811147016082884576, 1663283502591302741582428, 67730938329505268885691, 1621180429760032621795534, 301639839936536778504, 1188472095334778670691760, 39788748881415832531675, 1136490553730371771507633, 1027848508570006744403392, 2311398796429448186511, 1067532391029096365696612, 1153073373327894211943, 78930845994277067767181, 575967847772829851542932, 1141469769501982499636107, 13812511136026500145453, 4906843707459992382807, 29333157395488377166172, 1383604797393492553354211, 1204471237166312218792508, 1433172999720262538738715, 2288665786343496619726, 1390271979964798662941386, 1161863221561128837015679, 35474895780725773566979, 30924152695396171417186, 1253443595721680154798399, 1234128809828597192587744, 178476775002248679965, 1080496128793914140107395, 1307055493528575126590570, 952612760340467550690795, 102923163692515283841389, 1062720799275755655074301, 114500926810203752998264, 1323229342585811625969320, 6854737817387952177, 2711454054006209864, 1033258916952971468775696, 158367984761424320126280, 132654719105275397248632, 1001439568312701192690409, 1004847189927966508998813, 1082270853109546987084816, 1223833058642161669049637, 134628372547839971955, 1390971484655327854533, 1117263786182785234076882, 1069443651990396223342516, 1007251877916501420488581, 116928274969442651558187, 1098323903056760986860011, 1162672829087914903287005, 113590191158196902080989, 1910994445263740919770, 930382350182301099464013, 149975455568226423369509, 1119677283240742614014686, 115053084805001582138320, 1201851244977711673676122, 1338356123595536766553953, 6149243043014702840421, 1139208764317489194659101, 73658737431040117596849, 76337208036274889233357, 169038843203870143254, 104832131521023079667515, 86209925848812108309437, 1258830337229055743492167, 107716742799026941392, 1223801519732225675887500, 1509742297558562337395652, 1347157811382066138368656, 69069641193856691698284, 1295491835659881264854535, 197596934919882278697841, 139599019915947753101901, 1224882689729277163804675, 1251838498702813897544959, 1457155730738183609782440, 1149669075285739523887, 1382758427151984181039077, 1210637407879071163165120, 1046461417420476800517889, 215629885722336196112366, 1095906257736869297269966, 1249000728656960924401, 1192886069482989932889757, 377824885976470720314, 2111116048743559361036, 174405682902309021437715, 1141021499336432184948157, 1350823168134476291858989, 1440097607764396215688902, 327366373469218167356105, 1629226002237748193370472, 33394216789163070497924, 1130560344210772374943983, 1050959149602411655907555, 409467190697882911889836, 1193421889827659484020709, 3327068294724573052894, 1295706800670950108803874, 11917632271553432761276, 360519136695834161671746, 367665034095037924991257, 1214141442577797999495084, 1574742498866664119339146, 1452455761662152420525, 1626941272118542822661521, 327323985592538812656709, 18356572019878190775076, 1694559001453959814219782, 308868901617989628510757, 708232247976148080335452, 98006581321027779913, 254819004300279015785693, 533123878452560499308, 1287249076730065768023671, 1265556138092792559891942, 1626895893833727194929946, 441971131120074511497796, 37633276064933473227585, 1147082537306785474816633, 329166120176775202280122, 365344239002265134068024, 1739819871467573142081837, 379463617828813451237712, 1754634588544315270042307, 1149833751482504900005273, 380664419475775969827730, 1306192114470089974905262, 815502355665395464130, 1370858616974284782140247, 115804742265928341208, 279326924928451359516966, 1098563057115772704920460, 137279440505683593602, 1266160882312147793642743, 102332038534281031415, 238939435478011777974655, 316302810301076171939529, 303423722572589710696131, 1137987843391028774122148, 853405763298522105918584, 1280676736619260110911616, 12187355775025278494, 250028128940599724827434, 244420408863029755155856, 250989737082722245657729, 1508309108056897495668573, 1181361988496783697281464, 1529749072484058500945872, 236222524288074336492691, 1421282164116024491083048, 2586478645586775143, 1185874739399394159305758, 9609646433291135556999, 1086680729071637276147692, 1027640267830389364647657, 383026089094923087207675, 1310076793347631805892735, 365759017714558252085155, 6267037722589129343439, 1237880344333696750079843, 640871466352791711921, 1214845999484504649021181, 1281367642759861334726938, 344409614201610085508682, 384152655635269822903351, 5929269029512497783795, 7058556385181107066562, 1260628822699803009916613, 1198586077288140608804724, 1200332937842332640789480, 307275256277376678319379, 297038610862493883177278, 1333251326264254818512876, 316737756990187741588, 967219362345522313719429, 441765694736633340833824, 1425136756235405702823679, 453136562525896338338257, 6490399673019008680340, 488140484245202357627927, 529615128634938354908803, 1326366856354394510505424, 1170211436070267969219543, 443417073581625096734096, 436537735318231632159131, 3023781995420168637551, 372918121260812157503200, 1664233108790570719577, 1553711681057865501194905, 9581072738074585739476, 1088912042118500113324106, 259836014823362700662143, 326740463649110667110431, 1711487186441586411083060, 641422060820976819172419, 624303251536342466715340, 342823861848552780491748, 343440332587359145365109, 1053653270934712094673804, 946063608668575246811193, 9157859253505771129470, 9379185355409127536910, 154039794618093955054543, 4160431902841448678326, 970270997635480463464977, 918715770682287484426620, 1756557571822270334473485, 1752602798881704795075507, 12785671612322711161851, 363074208096141257579732, 1732875213201856509967471, 10399502227376220337646, 1750304900234513094213786, 11251727345566820566616, 1313149401425404544516796, 1481534777742840423172614, 771309819656051362642488, 346202048191888072700846, 11342683010503421822778, 8710400887266027394818, 275233730913923625308684, 436787955243954430628919, 1324734626365794017603168, 497856945790595012722864, 1318325337567897371596388, 1439163235605346192829917, 1327071342929462534155579, 72313747082614189785312, 1417931161394957324839368, 1597161471929787629602808, 63226097062411032056211, 60937745934974687709226, 1683734293536243353395236, 455567281893190248177950, 1509261495087806684853267, 1543530158939125239036332, 451566951177660006164533, 1509371004502651331463494, 1735995558916163222600764, 1306005179244659750684038, 1669627399155507806620433, 577904231703765481949338, 106867272817291642590166, 1559652739102555836014606, 1472456600583608300469508, 1244783285738420082257590, 23462988011113448441191, 1519637860960971584962670, 1049756593411573187498626, 1122570612129462019083932, 540277521478279939182277, 15436598672434736959102, 19114760617067569042408, 1083671400756335119606187, 1261434876918516054017952, 81730395562084934317514, 1162222055059284212018732, 1242620148838822625325147, 189587877450865134767267, 1047941660580034255660934, 1201727990869576104572507, 1239016800696014598655637, 105809413311343454041443, 105598410834411644272053, 7379929374836814406849, 25157171520140184153273, 19652093082873385977774, 78065077309970714977302, 1035202874115516176433581, 64827828945491421940719, 1099131920732940694183202, 1064080814434431830279776, 770294823140318658773599, 161783049382432668882982, 130362460958711022056499, 46369069299277499850636, 125328427702578933766096, 1030304813416142185859366, 1036186040590407366226049, 41520853867983337092338, 891751637370389051265703, 25457846673559248489438, 1137732200711440101359188, 68805028442246564063066, 978960529655031337707638, 114973715739220952284932, 121340724588564051773077, 303447918374682005839785, 345735133643199028912067, 333604867953928616351167, 1287613904041107445410001, 19409493837265021783400, 1218484515336221157520259, 859634036615839230788743, 729619860962612644684893, 16570661108182423404345, 742510784211512025792091, 348861280068206843128199, 350510642474713352913717, 354951155600945526559119, 647895849341283952002232, 1178352629547826306713644, 480133300340101797555790, 444833798545936744494390, 3317377373300831025166, 5004912252425438139971, 1080165245490691014021179, 1122561910934573025731921, 1076529453429074994888148, 1059705206934657100070359, 1056462980938012631120294, 2542776906621249007096]

private def directSupportCoeff (j : Fin 846) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 846) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 846) : Prop :=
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

private theorem supportThrough832 : ∀ j : Fin 64,directSupportValid (supportIndex 768 (by decide) j) := by
  decide +kernel

private theorem supportThrough846 : ∀ j : Fin 14,directSupportValid (supportIndex 832 (by decide) j) := by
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
  by_cases h832 : j.val<832
  · let offset : Fin 64 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough832 offset
    rwa [atIndex] at valid
  by_cases h846 : j.val<846
  · let offset : Fin 14 := ⟨j.val-832,by omega⟩
    have atIndex : supportIndex 832 (by decide) offset=j := by
      apply Fin.ext
      change 832+(j.val-832)=j.val
      omega
    have valid := supportThrough846 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 846 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3269479591238822609181062651629220796474822232010604397967555539915993725998826569955306874658849634328951460798764978989573624717247916368360674864233402870331850916068527635972732642984762954574657483568755516631331042062568222654388401118019840 (-188283962530158459/50000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2709010838263599231310024791063818306113642654981285115028182369750751852749199702254334050279412042808861017634362348772310028816626032145667572366893398599066804428362160813272781857825020609234841701752461654691139240476012204644884606760968323 (-1560074912151454887/500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269877614397216416909680200749494752493352800619132570140179469146072039827174177982118301563983439450640346958128544149241626426431113200451282603089552730266748362354678032129195633777189931659506582328472438908278141454355571904572754501730564 (-1883068842732051273/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269190704722904284135356189515419909450557776271173365753252599126960011616363476529787710835888095370631601495331956635532541740126087393515081693724099264760550704461254575171355288195822485989972543619969248049542214311756970632780932580278532 (-14708385242813061/3906250000000000:ℚ) true))))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3268314433857471324608190880582225572431913219519992853979636559897372299549919930554135397281228070835271653454330994941701660029809819098579779421435586477217554442933130057090003089523347979385168059003484382522081487455441302058431375743025410 (-1882168679392656879/500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3269878343711295211453252090886466814198403260101951478038963122735693617426504276287868215062536573172098426294496122558765993580394901235854776004026396106046753435593706248497658876146078359579094364561083356531614416889483302741612071739920514 (-470767311983224311/125000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 846 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3268912940246685110307705907961840028050718123278742706571244968904693653511512767174366345235582476909773151444924191410337902393554667935826087134552841197437877279043349580626726865375050703388512125011081096558458926002868443058028555287171201 (-47062833586296525603/12500000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269396215011480190078620741976952443217444247738486134506422905757648819189413769686636071326027493895802592594243979430339486369440404627254561099665626834139378678159336134352848643962122994617451057942645808956201667196991469991137633225310473 (-1882791675254601453/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268318627413422860712290013564627865603212536476438343572407974322612008068478963867977946771349740004133528465287986629010931669015663796142576739586478394098820223129895559798718630193918009129680891197696535203981119079502298252458445496025348 (-117635691419294643/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254270631725365486984495636956500214989961261099093752349193987928813187892402155028082839470699923456655162137118519098054313906920900516179591837375902544475334668737735904682890584318769838514736893686358399651391144799125713250147637125398657 (-187408105867634793/50000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3268693234380507973228088790418748707103111000410832320649650483922633715305620148926399549883370410672208509301787404870615227162330839340025521680993791786309042561350100081807197031541133984172647174435089482242210314596597505735495670132801794 (-941193406167955287/250000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.checkList model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3269878526039815104153387508766600842225894076549364671026903680928342328012715702696407786451739716877099823948350425836039751648967506592916907838423625055042110723670767221623249329442721833075518772056507475377790021461468612116507647208550530 (-1883069402631586479/500000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 846 47 4 :=
  .split 1 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 846 47 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3258952437405982572094664736245285851067727249614557946581311901157344113387605818105226886998816477980847137219523926811367271883165209775190204573272059890809173313593311949057046230471917061569265615023265958987417998829179256435461539120447745 (-375355443831328473/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3258952437405982572094664736245285851067727249614557946581311901157344113387605818105226886998816477980847137219523926811367271883165209775190204573272059890682781393389751109295586166934275016954729478413649704370000127657188051652056902990201089 (-469194303775500969/125000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 846 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3268616135463627382184249348260966780782949781773320303036145612821868243073472141032645084299538406342359107022148289688362559668846343980569584581838174179776168350433536562223309679217461466023147421292726477907768501687498187990066201002827904 (-117646399192049451/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268841519560845241434418362792241114201214169300853556885948549652248008877877954120489870299699572795355426362823839493122881362787029664997065182375508385806448560466561217049134456977723818733454856932785386441502007897795312920880013236928776 (-1882472216578588683/500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250088927127214162359553756024999668735754958886197173412261930579968987597797762796327330696241901968751581452238502860735319798495126374281782459572764571715917198885345983932567553099146419309090801511946148073014262633271465826668251763208320 (-1871672903875278981/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250741012054273133720979204658950814575518125434483544277241973130637356071002682749505791908765548860461038880770471811308683467648252766769403304625156647697886103678289004949758534562773415600444166211137890078301555489549474005113710170767624 (-936024190327733013/250000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 846 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3258449940005829933967504671961269559815100043222269611772111519188493251878820860986614034945438305310564669802171217630162562741080307439269663445128343599983349277706626106139907468918120240772790938972660757371234496912440246153275453495738625 (-23456098154822096343/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250112916351013371097633461216954058793181100815271309512452361976590347352613492548885059999219471032356689581096376837369735713169701308835218615308064531634244246125079579692540572725940499045506758341224286409379485759688864881950977127514376 (-374337334138472307/100000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269432784903135681531476154044483914958225665653360365042640282401275252938935846948356916254621812080442185951452866586757174837678653363914824393791805945433150914016505444501051820044070705137804525132005969479329387323177820601416418076737666 (-376562536749334389/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263792009349959131186172811272876401432594400403657756010330869801774092295454279648332467831842668192302345417549865021165126990447394392769860066688555388132896654101274154768434563771138062585592095181085855707250675946101688949055660597248130 (-939782161504891293/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3245165041266365438716733393491564728014753817560469055596851812637120294419932302176000130136668974847932181556896816177583210246713807982525248682388949617555191915077439755193094700121250220408317168261664742064426093241518370614545036157005954 (-233604662973093996609/62500000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 846 47 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269757355715042305612303236330806506210050594501868635973254651041770211842060818106896590452564330086788681365267422929092991591341007479068681938918265007518505602498523036850183361722818831320742773315792379558404241466408950468552622106730764 (-1882999576176630507/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247527810505566781762715603998229868460950239775484750177889448509482241075168041018705921006639818860439215045369045497792866731613536809832362105359230147852830544862367191742681174095637977041893706823028156610519562014276679811055104714531084 (-58443686729946658173/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3265825545376535946482650219620397089859874745562766311880683326547087600349149319734797783537353518699890819989762684357975873689848812181881857780756920647390333396417396303990967878027511079361873759241111700037309111357804360074352401965809934 (-1880735339100493767/500000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3225085227444346242279933741677548395048245909867379295354062412824714717087110141173468029683001582746594083908076598797619395730873562749408852870644973158426702070162169741965473076582651328298435066969629192523471623108966078630578977476202626 (-1857273669536906841/500000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3241647168761325492969389831706798994592345649116653732663223433237600983736557973702703427402443221779392780230443698176140919343368260705974086147962103509719206223305708255417506254288426490522958038683269672123813578046551549763367410141511810 (-1866811457057820837/500000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269152493874572248355770557307815858518498182872899413694297267146016281122646997799195065398453632729196085788533315226934046982527299420156201955699835258342901539761515774891175291598773385987678807725114348763301658635341913902440850581782796 (-470662818747127581/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264372491262658708392331931326564880506047078209721312835768943253113793510208368305319507744505813067669089550431676888469634833858097643675623858812100471378358749191809307023006994551476164773628300675190078050699704376910101226539883760373889 (-93994926923168541/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3242960481088357453295103827844419876944984184951236461388755697116069505428456566603699965674218017242997998326922895488942985254076598324969949779112347825080755802526965648486883398597727713182556245663519032563690982648587296761483255709860111 (-9337838632973388723/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3257990055385412182512074644257893603922277126948435292204991036803261749011993162883848962259452748092314943971600952558913098169672037460287678283131797378445466003397212741833217381815268185291458888382177125465499365326981673827025553029234959 (-1876223070491215761/500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3265792674149136406102853596640194376075030986143910701696632937268287344909411211926284921420736268567484084611074020026193131082717936798544206341463850958100114529622590494883259876905816514468389572781276530342797104349271052113293294480953474 (-94035821550276046107/25000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 846 47 4 :=
  .split 1 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3242632393940714825534199884096089721770248419030722671658313463364708984216515939653113238429848800774331001880251204462799524195919642588208066619324797348198135799527545785041042507298304249614056065274332194800915366345096836216863458429243521 (-116711172486645789/31250000000000000:ℚ) true)

private theorem packedTree29OK : packedTree29.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 846 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269677886527407164487236580715977446889868171648410711594502431760679791660520484623761913245657099958566058298710930636984681992420004307025894901269331668831617943940756273914504232104168691589955223505719479377401472766666629353518072424464655 (-941476924318017249/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250051159076715465424577265966396899767854203343369175019196802709479806595854375633659884469490504117840738767184702607897253892873835299376501817082878338077122834612095056953615225341745228724878461561221966840910289353799255916544206619705615 (-1871651170806071529/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247471392852200601661032657167949071709115347957341964370769597118442205406834534681328582937283721704281147583136574458404179353769164535845228760539668974769213497198305635818862904484303472248018189182939364038357700894689964381979767685939471 (-467541370356554697/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231706357400745126410427229141578111576974851778245994758792811388512226428050361685638550684320981285139941626772283387293306306043576894451088345242011647344498206437794712790594759653939572791175951308528113163613752379609646503986447454118018 (-1861086663628142421/500000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3168939738464625383532788431476795547304629588802926685101137186113652832997676817406287684547465824688172102765260764580186228389828684137154654789293159716998655920814282632959695875697753898949014925326899975757599730609925582075897021080699153 (-933534923117220819/250000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 846 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269735398151890350358023676267979885019866645245893367317000793823029911157949952528559121893851744891462508112616071318906878624237432014356528265367675698439326604551665109275646983469300767385571144740491829739331653011303786320877078223683855 (-941493495608644923/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247044613881565391980433146850034668796132769598816818215439897004255323088534267361492704654501339051333920252440963948033510888410264404521259577979984436030280354534839465609017179005024981771912021507428576650859528482512225759390177412677903 (-186991970784589170009/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3260055655184516097973467220784496924007021746716914037550869717201980226680275502308360165805550238777943365793275040159156601193384195116416955376846949019419832519236699046970061650374384013699104181202056409917470907228630651732936367275933967 (-1877412547333212663/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254425975624106111128266790704648736992478670229814559140751402655427775184519034253157719360337635474846619149105468123369807954813632856654935091023006891829427699101347194218337701778152736239830835671654708025823922051112432376855821320732802 (-58567828460231907/15625000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3170003443048257863352929190022977177627680746924091458439562621316102105934363722697216673954854998403605505564839835286867056752085374002909450740660566516794309346635425725066661697562048679932763004267417089140398521626593470204007227911471377 (-376594502915749611/100000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3268741733766734638451412875150794578303276460641928423297796042617839426212332696574647479546981903340452545037656455816598451584500430526061893165119424129274709254231903902130551691776140285032639267163532984812454340782622058327691338580918545 (-1882414741333438887/500000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2746518549683205698282761797705979800068206987214629214467836659399185809343895417241128427864964596710584486627836401548724219300990667258870963271177987475235048300926529799285195769754959777737995577119135891799998145553920190714417101414498575 (-470104754121489429/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2474335904811021651809233776563486652336520210655743197196747762664155146242606908631411952222489598115401141527902216960953892614082329243458592281917146108620589116850290854189072034908895897741324154797027552884041885918448750488585686774350095 (-372011434501355343/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2075725466255337654824578959618299050476566285714920734385273120843778402480952523309860354792666963420377216188570674542536385694101876223410015314011570489044434929171232310289977130418250624156619275315654239410595398368714357283424535217508482 (-917623099388829537/250000000000000000:ℚ) true)))

private theorem packedTree37OK : packedTree37.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 846 47 4 :=
  .split 1 false packedTree33 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree30 packedTree39

private theorem packedTree40OK : packedTree40.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3268898275824318657601047882370380812892464161419571822666133404645209911671585193223637135772213953154465032734120383767200635387681480313574935555581600550835723482214964407095100520422631030205470914215743078799433378244410999475199939078365312 (-470626221419007483/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250369322343502641527528220595628058030960185458609619698728417175670177012154694015892212495788332982907457786702947796060887736570910313791311001871897155239123688017034549922183031473814013756004702588607177680235572459744827583515520150610048 (-1871834341567126803/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3251474155031781945329092749231088077613922302865718533027541949732556436773202189289610960833085564539658365123069281154966593408873861111289780382047537865606487256987901859630020920616930678974450182266067833153358461188909593514634066682519827 (-9362353024071484239/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240761234484350592424668208884023946308539345114504231615984188004076929153700682871006859140998714138164836751259836877451124213417415906801163503425006813640095908420506639184535952705263837049596111655713346532381334655709310195609571371680021 (-233287656909507921/62500000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3237098697322434351765010809659883691582172057665079861415728393159693273444987205337860148889681459856405540189863861839612840974044061474551320974933577313126132438110687884909953407547871876401522100934025390712786988046735430413112783994257685 (-116512002280915869/31250000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3113139840170433573282955651400457231593741904826733623068345669664981265308301776850490994929590775547312035951314848959504341136162152354856162713362758462467858096794945121286041176911437053979687368137271521165086756951825956365306828314824833 (-375347418528558789051/100000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree43 packedTree44

private theorem packedTree45OK : packedTree45.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3249444421857186206888972082723758887250590851005122349085820793101562936338989154021804014170785771787555454179667781121688538963862703319713276238742168402775994309990447442399714941244900631200878421062395224972807133756234776709852055214129430 (-93565084736574819021/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3043753784328454194119311022542836261135743517120301321764073570896718477586463421368899997579686771671197570613489804910946362204567781636337715655543615321495565730446102094850815431752178686461961321943413142349943651465357044596212603197227286 (-1872739536224184489/500000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3231493293502069065961764672192095012913630049147879303457591383676088086170119996215461586435796794266327496638801988243172188070431662222036814443297422302308897987923229743255947539093167815131701731863399944049963011305293013447525974558015774 (-18750765326985297/5000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3222140882321328082716432380995217271324247293468931186722945975246536144656192910164422958368925238032649336249862042060433265444272683035538765655274722860391123000451622585977156003505600807182819892865567967384889926990320926248400891859693855 (-1869792499609741560699/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705251574147925302058595308965336709245427086337672014558471614057240337954312014132611578294821306154695540323529414896809566217397826879871714589160333417284314315296364134403407479481685812528185956584975090704357535854900712443095298888929570 (-1879503539714937434229/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2495194652115913245695922929080133624460867337163056397942798059991864182336654978205480439307178494553253506567987257379296408869185176156823864256245797251851475815309010228939940076587446923350993732885137259588320697028463129256612088045060225 (-937298525555811340041/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2160004766755535558292821793261463189375816464706921716163288684461193635324912664246173290236979349160848840991491626291986883713659696568041551876198546775964176029528776604313741115411148305145335360036429830886022186927096620753751805730840868 (-470729983009689948801/125000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 2473676709071696171071404764791162328609397154800650757630207969364304985932077148190507373436131058266461390725030226848473876298487271463347104679227855250021976820731927807704442000174353784142222312463133742352113936726036639912531482090832152 (-373310616759490083/100000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree49 packedTree50

private theorem packedTree51OK : packedTree51.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2930292856352286638205644264074349334108194003313155728873034000582293349535251846293174339168962883826475355817188098662462459227307199613274919494034481180389652107593548069433760059072322219789282440242930438891359991557320132111989622152528158 (-1862243795532764463/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2444334502263779029119713700262302224202485596648310989953139846536521623165775673775566832367583687821255139620832693331923210247434734971597950175913143161760258444986530809701789649917285988034984054128808970307113434790144266865805887176343844 (-1881403645319715987/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2269682247714328386826730790869251927636444473483268059531391790903784241579063713998595683968383065129213227902469191734160346497300059391381441691731770375139583699072503592587443552648257157645942179060474921727329770674126723729923783276790040 (-1863658136411794113/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1742176537571801994558626809252504198959705630170621099984358757997880089050093195807221309923902132097665720080678365899487394385001987446090693157325568267826165459338417572396125980512135736319003494359688372816238194105452086322882781718151448 (-459420720796836303/125000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree46 packedTree53

private theorem packedTree54OK : packedTree54.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree45 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3268339803568633970936902210792730676830271083452197870532411015411961914918585882662932816181490036587643781911687552259185317770008495962727199528728807535172454374969461910839223564009452468057357769681743319979547248849226193412385044613202194 (-1882183326208033233/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257208777678715764879203934907601680389806407738538477151653647265822965798794129575853799806309387382324003330347582406948718236863110023906904270192758440935023504732186199381941436139324206242889203886702844921952693474538580389122180441501970 (-93788654223928206507/25000000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 846 47 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3254952149684882284884152570942627889399909556610171702988981708113294230311908442197523960342438887814341743663639119904296151236760025061467495613088837776087301372757290116199272203254486908395345308643949147025765077017087560130629682951196801 (-9372367837794078957/2500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2213773343012317719212318155101448713158476291020684206007746761941505711586859676240910552769686912977534064347447621748068691607726681830375718035417694334671206959468620452631956785898904276904539067482979018351082931940703828237811799736353043 (-941113780122494259573/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2944215774675865277182020483793771052085147237561070788702782515250252626413872299316842565762372341906627733351332639002450154481717148278080271963500635884058450044699084721984636905866174413096141718416813961275993420865959950932106264493064468 (-375864722937341913/100000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3246969911282371476756341358824351981666597696099816776687329790736480865018747803955040685065982967251432889654955538735119231444156803311971561160610338944890684159734205091917407380493326634589788023142687999199016694135125746430573245622775939 (-29416422908242389/7812500000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2920845009214974440547765277923812745685978435859099769866374001818417119454251873009312158053029339896327460998854416223702046598775467439360114896340127629127349012354298019688398802579388479059175089114890473198131259004838482147014103231008899 (-372155583028890614511/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665146645059780669485995892303961876440985953155248737326690164967548367531352009032365857727380242022440172026867839445818920456175847498265555702641307657850725720686592077995743632052883127015649294791413295780867836688146270704945089684078888 (-932289364548927722349/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2897321843158588838230803837024667591356657958065757783294097507266973288636990783549199004090953585608605012914389248265732825899008878091274897544329320030638156955979158408679937475812365407228197350651149401712346845668689187110062830666023201 (-941055122802571077/250000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3058868427903390528871313692899038886694871950709352285450437094517152429663050433840115953641860501400663900233515989773392544782585054392692363779133393751054064109929046974686461376861002713730678088767757189434621633841402691906875017944314156 (-930599641325854867791/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2194607776481681025689567828424289020312709333313505458388592731990193611332714117550325875022947588522351995608063282057162152270437427549620373132198809399287319626143578547604705991528528070520199284662864047511419997705001641218063834244088108 (-1875501119503096081521/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2909452263758565863260675272836119761821702048777520888074001086717165145422177311740797490185882557033664660774776398271867156120968796419411996749274571276726533832712258333832970745895528364824467135737146595931506881100137947442380761303253292 (-187739150592711003849/50000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2828498401034383979972828736109088344812455089849181678097307094782851455351852865036492498610448800326606373045904137883008671015708732500406258010284319026161460065385010754353892779080585981523560530807967644824729436569313624431195130260123942 (-1872786715800026665233/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1398287732492035914711185917457379606541233468102937955594566559401686373147374751325481868028770656410661457363881184407974693539296959554837336338720238862104830394755997734249139791230873307065489176793734963857239100912363111774540242170630445 (-1872098407022647505043/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2586191065514639684470099620280848307318672421109985168965758330727771352100804596856416025749246518269679267342128453619901614038082825536879879947511388296131934599957591455889823024123711841177501277128210549510081935983799881303650933365891201 (-116938906502438596407/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1628103246238927284268950273670477804506952220890807281105985015309495533073580320822612280386428069024628752067091801880161601000764061501677812457631842321081473754123186599985774142082187839846780209686883127179443815224704731802663806654275885 (-932558386085734293951/250000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 846 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2786802525377644806152784518000427788929214917864565701143097986109601961105119735587118452567357929943540314847241093925710343526306356210972032718075491680578843533836062923790134662102099608354741767580066654283770276401370324248687812567883904 (-468465460288724781/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2585648039089261960037169564943820221376594361048401665711524024058547820994653772203340251351013188612232061171313919959959925290418911183393798637789056266143645273472331526051972401277039472998912279505767748889632250989462717665180750998044966 (-939620572953510747/250000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree59 packedTree64

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree58 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 3250703660754676815088963246212871934411399821606665435452123120720180887757416177778621437619119211408715199777932753533305553944593319157516090992256322181852320729779331097482785234664861856455907687634431485917674756488408064382954335211782430 (-470132500441896963/125000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3255446286020062377511114054991510902337528841086570198168148985842943021356525801471901190547108328704766186124797143029506702815687755829561037435870856396042737167557202580427423202086078070518105282875374872011562359093159636510020432927305857 (-937379036029862764233/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1245169856600501768757548793220933059331643367797729220588468478966627148375118189399046295388791274653055853043083970128437488594149290013542204763353811336125533730080567595874691538154639125825116319008754325032391548289800170707858760991568164 (-941496922378900728243/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3066412192263076112793941980567296692335896055054664716147248090243824923536818058537685808811785804350711069169199552041893713646555278581279271506120552256971793913481489183350057272899555284841074379979634575160191271918004915450630717928505473 (-117398909509263084153/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1549791844703087583482284510104401035947625634064231030872247328264343538742323742123342649644497461081605981238831698096495431562095787540136094706399423433102125317603705236728938651686508398448492953005140507406596125212449374223013365673550116 (-1881840329731320257571/500000000000000000000:ℚ) true)))

private theorem packedTree68OK : packedTree68.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 846 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2611480473987797886868549344795794078565420282550667994380251946154912534040706300820961225718500165728635820169241243378572172141890853465064727316500499177189085886906774001550313149657637207961520236425962178349140530040056039681945344771735854 (-234971515151634618309/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1805914837282993657250418701394467335531386105226407349806435199629141494253419738787959812815409597557474325162307506879333988977067892193353943788457084757301689321722838478495171102557605316575488983839095099464133176608087145140388572854341934 (-1882084568005187694801/500000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 846 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2495359008252911253110116341536973354801026736878529831062393270867473620418613385474260605499076370268771006746268453782534990102891501038436098485933249460106296237589731691115176225963040227916301697744156090502186195221668311370069775617290527 (-467873688176752163049/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1075329824717080477545636642394490267476755036461667368060484004346414641175774235437790084950407535346830103341493842481272701919906425480760258203006800011149834881345162193340832873932373880838181485080203022555232209290494093475930722719396127 (-1875524372424596282613/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1170798860890523593099608013145550293436274481584951123222118096204715852277306671228368821628174295982306189928696405682591237396506672625910048106248107072262005654545383264045495348985093765429525454873889487909176247274402639315800267814781215 (-58839748532815489977/15625000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 846 47 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2653161711269102503527302491634950285944330875944488655821677184283315840076718995561176784780219818960236256890612657866454211335316706039022388476669122801836092373219391000991307737644779486548755319647355107002249257458427077004691566273913134 (-467599420529699991867/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2119296173985765146863704775154505326436579733288381453308373783308353654889554953842445138525830755369801634547249082539332773929031181541536019662541065605870298061500131559872556930867121116195468839007755357799888144981518462976801055751176494 (-467778776033631046359/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2393061925300198831809756726068025072025669677713679630150458082252455776924790033339910806366486287106525595770237241623057411558869621894425416444820656462170178691411050599891957809263218167289607644072003041603564179474655526103633092721672494 (-29132211899182756293/7812500000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 846 47 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2456919858567212586842954622413765016784087700861785166830018086091470553168239245443974945617125979778239190428707065235799196851214470719554694017324725645871092951288809745671329072778870502064584631335221552557377601765502434127854535964520736 (-234232747598002509489/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1402974408948821268435207206045170415114685367094328644638946861371101768888631017174659898866095150111586648377564202484726099109255707958392696758105712075115812777395393999271216069574798833025615706986689528204522753305286825710379743033241887 (-1870850755895007632517/500000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree72 packedTree75

private theorem packedTree76OK : packedTree76.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 846 47 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1610429517702990702000918366409264644012806821301046976166854234763434244645216093789313991585876886404473769554755145546064422438902649447902768676559387616131731003593561160200627588466098770185065020185673509530247593541696062913169322028372253 (-37522262731177262457/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 788723535312498721752551681394935709657408405566302584737201609401714435187672113552635322244075302996700227549717359243289094097117552209365982834106024157646050663882593597526203424394372290892426385505765448646461610693488785757954248784556317 (-467920578952898747763/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 639976855444894312786244572147755553183277684073062736324429395835138760221355298517017219640077962528563940252313461956378605184218186819948740028738808731328353009750547987342544561726112584101343303409144492892872327278969223668261836314820893 (-1874123166590558713659/500000000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree69 packedTree78

private theorem packedTree79OK : packedTree79.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree66 packedTree79

private theorem packedTree80OK : packedTree80.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 846 47 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3247650934350192154742420991965784617319684444273264566727177114730407535677382846028365176433355263114545949100034037066686454818038083494905698124854430343251076549091604539758231399510668271726934065821034716290184660608132574951414361102348417 (-935134449611445723/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3088628167021304466654892268537182480549482730707131287286270685056871740244342925302232590023858595635829362424866226920992289346376858964555407973167396814497216366124407824529550252096631535939111839376707712078929706102537324188674234628604199 (-1875469157584117947/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1678708318492071696844276514212093289298393233306853927760836845925139719908223237317439382819034256317028766595267684343518030195427913892815308762345838615780538982064353473646825180577937603742005584567965850198230338246425559122716552545075476 (-468618940065785054163/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574595972797733266434011349893469191848204263776347142061779123707812797339338615001532530088862418817683532520316426074810475313894176443672033776114908575819530974917038471950048877760684952764440565176200313821178793739271206909698809127665940 (-1871860570731504045543/500000000000000000000:ℚ) true))))

private theorem packedTree81OK : packedTree81.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 2264579315247184511084322684329645719050272994083685897517857121899173330878350598372728342856093971074833100146947730883004248600223827769965071134641303941156660288527266050534017794564741384737007904967891536670489903583938475616205932029833346 (-941427483754117628241/250000000000000000000:ℚ) true)

private theorem packedTree82OK : packedTree82.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 846 47 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3040246591065279052347064261542490711794666729165963603786629844029397561514867075157634219462989027458361514609057814253585351089670757212038574228178611838574816014885377083228063720233138569447185271274497541830390153017773699479937514519560478 (-930163353123698469/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2587926650693179055961123307112601925779083716921350355256586620298460087271176280848007720381498217280976233984233819183027066063574040275367045956061141141355981758548235593291688588654434528037974619478576177066517968704614453161376907052089636 (-941459765210801181/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2521045840805041444823947720060726119686682340385190274938901632762137090045487078957121515109214284588093323016865067343325139380655486181425450960126368241236111462940742360762983884459278414513750700881937198661914016236572806001774352679207192 (-14641434370697481/3906250000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1771860532213266525320356130995557065052062590037839725429749093221302050297965682788278177603658052171855793751037257916511674662918924347593424682104196555496644693783710419798424034005604938127613693586480363425032802095180692260509604850336024 (-940317056874587920821/250000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree80 packedTree85

private theorem packedTree86OK : packedTree86.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2707306561496577082740723953233703892693179063484669559088251675017486582105693897619396479783888329047067916066234965421098542321103231162542652600179993190905861580551502425501753603153522405634377843805708176801194167658038819100982142814081301 (-234994927234391493/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2650336140153169594224383680551770195219335405969440662929418882662423108301273392742377426721871909036646587535960062470894536266961702024505864729043303406831718804767649665013115258260444479924323652257309513521766503299623226211047119200878869 (-18723818271887161713/5000000000000000000:ℚ) true))

private theorem packedTree87OK : packedTree87.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2547479517020585489262590949222084334981159864862619012058687793915382458533284698185398094436370694519338772426308521592575571609336636566958372823883865368953453535303565659076492685774697263492851268180207766070373997312235387653264438715117697 (-47045836006308558969/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2430782700618480220264540957462583544863272351772234057330638655233254420759003364845772285755135935744935231539052089561454721862496985620619377518218623637452079605815635490305186445804570503458802943496084721238006875760648022006484521019408667 (-1882713589374704139/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2388027339980991738796423259219439012856320520638292285555046210908582042686762272305292471280889907406084715690051439248396378183302587154971185038386382312192462150427408858853928236105883617269539255059324120444983127125519209810212556780765461 (-75057919291838871/20000000000000000:ℚ) true))

private theorem packedTree88OK : packedTree88.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 846 47 4 :=
  .split 2 false packedTree87 packedTree88

private theorem packedTree89OK : packedTree89.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 846 47 4 :=
  .leaf (decodeClippedLeaf 16 2206442434175856332213140827016283907405944582350116666221083491982948747589702603011715436971525875869593187963452631605717204444303838132642165406493326259889177587818421083607524421890942642300622126356752291862129115429024214098463248827785346 (-1869569486900791149/500000000000000000:ℚ) true)

private theorem packedTree90OK : packedTree90.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 846 47 4 :=
  .split 1 true packedTree89 packedTree90

private theorem packedTree91OK : packedTree91.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 846 47 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1930007601709211241070448312975230312167891348126792378385367214788859036676695732810971777887630294938352149052981757246331570176323539583948235062022419257196629229180727736729466760679053342373586556375641292080930763051155553239207336480768280 (-941314359132505263/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1735945460412794477699017514679621641720967205977237831826491170071703118225829207439389201566217616230741719523186719999028666756807052928212155043528132727416726872751328435444543256306369620195296536490186479945659711553911339009417367653351704 (-909095814367333497/250000000000000000:ℚ) true))

private theorem packedTree92OK : packedTree92.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree93 : ClippedChartTree 846 47 4 :=
  .split 0 true packedTree91 packedTree92

private theorem packedTree93OK : packedTree93.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree91OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 846 47 4 :=
  .split 2 true packedTree86 packedTree93

private theorem packedTree94OK : packedTree94.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 846 47 4 :=
  .split 1 false packedTree55 packedTree94

private theorem packedTree95OK : packedTree95.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree94OK⟩

private def packedTree96 : ClippedChartTree 846 47 4 :=
  .split 0 false packedTree40 packedTree95

private theorem packedTree96OK : packedTree96.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree95OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree96 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree96OK

private theorem numeric310Positive0TailsG1S0Grouped4Support16Direct (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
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




private theorem physical310Positive0TailsG1S0Grouped4Support16Direct (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False := by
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
  apply numeric310Positive0TailsG1S0Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 1 1≤pair X 1 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG1S0Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
