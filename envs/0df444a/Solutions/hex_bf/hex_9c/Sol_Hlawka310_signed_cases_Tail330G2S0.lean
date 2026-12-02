-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G2S0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:54:10.767165+00:00
-- url     : https://prove2.me/submissions/001301e8-73d9-4357-aa14-ccf72ad571c8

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

private def supportWords : Array ℕ := #[988774633387584849531752308054261297556177368000996624369870843095990957122800108728608200486492925757095733293109726002728540761891077988300083321306849985263301623923060070310303961151301303006993912089288717084842001866723920046635374606937732221190248971937203192656299410138774366731876634689775327528045236285571296029879890775825843354727245710959919238237263915598407715602020268063724855369885440691126243,
  957066505774898403393953245857891068786935927414204708209200594775819960625143770851029767527732954149811445366806720774939918626339244344346477750744779486850709582739015114283251846383078472067174487578768193721331468216044876452088592756334035377322200239941523511368675490903703312531135708518889444229287327050447950020298209966963524840584929694011774203368659696680747892199004040170761462474502116077640342,
  1025699871026968140185231235290055128242903351789735505024983612269483792361159945039816498336824591225187768984912264073085344338675330604064832959279489828125239778630634782488341794665494418884858663472449176113917230195894209169318601558185873762633969590550797352822948055666987003548743598265862532480600834576819097510776607911596037017807905290372328062746344167765091490444093658628956626944532545160241609,
  752269946989131595129611480699338441953149550270769034106986042850700662312963606168438639914868919626981042820261898140417173021149716023941073466280375566901918741044524129750456141514831405385443803759459729095340172123347357634249469967914266444850232779327434531477990299476968068641118789621264482467346644409870193879276913419491089479305617032019384526168998915531336774333282093700814402227942461664179484,
  521447757421954933740806658239687253066560926939481350432467793284458547060141518035815736607824160747976392762747550762460812054272510636823199672010454634996817441312916442773656211789928329010529108982102166355615818009889217221776174433314929048261889964905331680392869083220134118708983368175146241350502889441480759459237942664758189882368242093369124283700738977093711412018233053230347000277585530419764387,
  735180559613927866588343857058945531687452493368741480848839702224889072360995548153488271973061680067967364536137386131075521620399698505238072391296173033642511882196595639668451946502020602234420974632673374564818011106990781473585255446386409304488876484128911085573501665532358421570918999343771201784182599731792186323310499701136555928532660622986169254373886806397166774455853035316959795109820042254089662,
  1172097385474049106646319731242748556549220534552299928542064592224827498951399250135914752544728717869536055571596683357581582629505938804186250037343711210240222974787595750022946123637444384901647019563154767476441617444427730370776818777868484675470559813371693991922130181073590841004559048257037905538339879779589652213566775122134694833856728388137004591887381135879701284385303590957650328084664527291060635,
  769983281713793596480860999262484235538373067379458698621301130799138707678200718255726724591294310946839383073079393207750256908543911164654100893047069328103348795190278154230198967157397851843980618902463828362502608884867785627347337799199153558332971179637444361053143019871407451629172856217178951382317912341258423439611992146734608923002215786410764479719909866882538580626453842940878355329025053645306979,
  512589894956910788234087383533033159553712036992499961632547142140497958146403686028699448755037877451984004988314915415375489991677436446264694598415753887332937835888675376110129429983940620670716936294273564898854771719216883807712425639496954250232241248900934124506821727917143812124450304059653458430365939310854266465486423162371304567526688361491211669232852057534911408698440594029856193157012270172782060,
  536671782545082629153330968737444149749452808672874808702346756916953913014219467362973110792784520254749927382330199216734632075110350170470819777116027981542553055922156367944677082606968671673665990890081621261704763095562494391087967229170546053561993265537849496370746016472891930558022511095459540914474216031296973694050378335244333794182214077487618604906065578891456814368189951597253511831991511491256416,
  956815091220771371204162599051737119844273708058870272382340716724456996372650980848441344504718557439999636421767824631430860249205864903261838512477812855867687186242051317409804212814478643057030395235316874153002232939480940898210709017472352604856583160617389058659135523564782081335701134015666615207818416945793455972329713656588664885168842994316744325681280462272709237002578943788631703722936698202022212,
  845449707571508694832305981620620996219150053675535008575205788000095886475256254106133275386314181580769958324273497591093623477425014489127175027808364344799486016332091166416669514815965353867763752247671876166225392505755091683619425102932187375269046877304815089725367251310603148789535935369921807199692216157230334129364909176607274280745092516129315668109893613620248111693767624145637637530315278921104602,
  1064367497230125082981477728369804483106442387922574251559099958899624641295599474404905153008985395661397466184611145266198843564697093400116012918283359365587723458051406036483055010729303490938492739592999666034498604400363923938831497892272704971908546694022711427003256548471532465966088251165666555827928948301827124330336238091757289748808602172884868233896436568287639593719585583708434866784635292195480130,
  1019469339234067037637845595162690322321376394096839375704276054911077139502996237978413984091829994271544902355680597007321668541737861982948013319017310821688575411804603709702163627265303275088373277947975846860114993814577223955017152643633479843377942032287997832244207653749992282483693089143952612413960056524006946361251480602967462548876143822543497476431757625321072497195620627686895224766629497977847601,
  525043902031913881220052893171526535517169237440954002258425559328625391031793343448912699252135191754934674641842379704270008564965648168259715692949566821392109649826725302829580157653978069655963180007499628356443070694634574584532528745300332771673218832812491448995495279025172523783538123778461782778695227306373923642620993920707828280502280399753069488035670031143071629160422741769704926502628487550123573,
  582653374816216033681896566061097750896504329148363759783464464737305335115643944629544338636546669592486563507282538209196586059791801114491162472818002519855424224634435036454027784783764103081028839268064058614378158765645407840323893218989926949182463431727078987262959221090891580898949890621885014717646345606142075791702338055663721931922663408259006032428403538039455106156039716150088288064404827079768169,
  1031786592793234444406911634673156896683848294601749884674502684971211870393060680636787958684166891794631175439946901529738572200994327334985715953916310925432815323988967524937205033396599867603926392327248993599545643350414042101704745836970720670009830324268780129652295511265888439132423922913585575566498132396788230864312027008978535379448215015378280387203325814809538834708028734467984847615767035233865356,
  578460075164944088921043017527373043650446744896987046335699563837587013381172249528694168058085761904069846067251037409858776847693225045603053147853640731607712725098811634940598424593900409104966551788037122855562142858716468354293401260621178514355809824628038911577884655029323408300145040205483244396308209695073594601179858299010238862494150162655026894543591785607952399685161753446415197780174661004939360,
  1043317758283836735462811647892323510062760981271347415848423213895387127573647726049893163011315373911437754876455406302723276818886580326137489540804595245908120146050654792757606192873022606922935034515066060702098052731510523117294735332780588135532076663654318322681925237890390532675790712824493546743596496610667257904548714552191330717248140941571750538286173953623543222956262965776075533913623344469630446,
  746543687431738906878827965271872320173726993168732096905547901681615397430386564775663057062751092686607097722379149995798008718217949971414094090328011454604130348664187280813454052111401254554782361907690516478698620842569076951449738932009843531567532177855702337958679589759344073051243506017954048981332946802091852834677308427259645178803850438558437648781249085460469240168975300871792522159610244400409583,
  921557128286910795543365791997322845533168837843421809841716268703458836069135525958588415665225315637975269482258107534041984488552265021744866151843665541000486001790670419867286794160217136366622098285589756879437309528861694798403711320272898119833812692608724908384060726481261590034063257784293729769828147227096939805346763479220420980984993517495577340263585274395478594662477242896850137939246057158137549,
  1071802380071320819640136457044060560094746318873468718379941614350627010138093476352450860214301903745266306064290162128274922141457097590805454710205681018602912722483310429396305717189728997611028948982815486460594583081381122527717192450744215296638839793005862311218548185282055714452998916880933834556968272798514696187109523493044984615166969801657140866422906045969258126280677491379463845304447604166896654,
  531545338404733933343242158218887827448594184231132545522266245996303479721340959648922445917343544537381324740982920637155121311293185199448901088961388655329119864874959993109510078760171762133802940608596785175081935753359813300032323330757933191442102498065794907313617836972387726651436287271284755408965706285475227552296544663181233656071650112651299846310437797941215930639153790791174489371732654423125867,
  702643459124607937555420070787817482143411220853674252827711895253870139077855405343517293432273051952652582479415999305837818777958450658159830822193593685257821397501445638435278603027975519628090340956699963863274541450249997310832068961068258270111309474550012887685951010457701818540606719407263720286556768083773997620573107377805621594472215576489958653608276989606699525551122872285431168252802716699403161,
  640361835920186433525501747605682006837717114838186357427068592410213548741646485571975522838423347627699368907051947840432600085593778353778718301411018256673181089885548745798832199767983399982711161396991729227671713115246464576458640974505074993136673460857202532801377388609968770435974692565913285592909003711129970749975551075838692915223601931339317787958591389115930521963512790937550783191102611988375899,
  571452111002617203273121836213810513488466271321634382471214560806556583236196573041972454986625516142254730111082340492905036390504367895902321835586584479344892459354102532713548758840769003372468929389979946066952566753839787356259284989461344190265970245247099263020112137103102741308965097651296174269806302666888439872683026324390136837839339595292411753223366025621779242171429552213985157931810861697480005,
  966291716189543189098440550683148541503635973055002212423942885164248513529006738928098130472791658972144511534341923896047455858605847343070665316940648414583018881672965363367920108342756288414660775403170098716428683955234059540508403578557098880054520999923485862556881196901050059621584880456749420075225974194455199334159802266513751152654598934752824833651562418650875978146112849829430304136560386466661895,
  961316494236258976120187818276821003855764683395693356439250846312065335519658824406733992101192873498619441198377922787670592906707475903045145579451974484146508481987529964237206046909823931263137514126542840130040412206137182977010595601202699793079652377882787684300481829623446058852186498772007818924611590779707369595209240695232393946456500076535691381679570851451043728113444747461354611755081223000201199,
  546113683161742510148331431517745557329209190944714380721509288515392431729314751673378359264561132716443285520595118367935760594199062882129634864059681175601967687605323797542789499688754170419910587746979997340344726242353776850722694268668806732370596010581572007289782804002472052262145316927211885115969317446954447252648834835708683935804002034299105531445068226008546666890058858091862387744297964596755114,
  987101129696047312007282754903943944001918505887407379220955613678226662155867070088294386366867090646976026043715151744434655107354340519887723830407314668467145312298816521999479781596709989877610249292047563308094564937001125226611432782849997417265841126764693151060927604991952317100865390363591390487099626426267361366681766053314307237786626173878925028132469055548890085787624084405708672624917296932779367,
  1052145281985252104267008039505797758506990904012834614203967516259796324793523627034075264555081921623312817836025416720566618935770510517450292628610449326243207750737817838570346647324617059816666388403030129528601438667053164972133003729752040420186523098759456098663843732195996096456984729590604230592839977643430211204758033595976891119423317399101231756794364545975905747031050104125734507859064716607232904,
  1046656103568836219071034896304346177053775128488908179327812770703078203978559305238338780498773746031394132797606591886178364114313748143455503384748820739449669301917237138648756200252592069942468319529434158323157975034218510091267676847267485449505245984168847852143771471359640123060680107503133020297507150613477513176793371154740288722402391777088481377682159676399247494442563622362420373333540783950917687,
  1038052132036964879610003938776095139377132522698762036843095233537407995487196459456869994260141192613435675630397674639075578820092274543203375309247736510709939462602724837146949671862748873315191581102544317721750003190520400453784118778168547217975457713136387085083546770055230073901788126783255838036227784427857968693933345918718830501329397763810271261454120390244808765055174187228867870568918161114768452,
  583613190334672471474911939104674058989545103772505348362263752114884824729365450045533120199619580061251847148548435061631541265128818850427132161306817410529077059968723890931598813428642076168379745295825451891491302236453122509362066269883583129580483541103219503546582314140898010735839657764410174363062287233299627217129576464973539935488876044228271614792392046342935319138999839100074517246425420194178856,
  765807916040039191892133938542581237485858599212167661822679725392361883997941737410239283139031105904985505948613251264091594848887141371540193136960436647778630607885191194676137693871054975634460972970176850890862781335736515138114256601365027692800255813923067736639088472109305932862217339288521552557394304363647404646801667148326922441155923581814499130176849989930914037957849803736928926956987449432335715,
  787181100290279762301905439380403728248108408903414545994384918210857770411054832623022183655200122800827480581948159226656545051479222543950457466480483225851795312020164834579203402943896858399532227117677171585189835490136132365030484742929763662976301968224045503872167069914560934152442866974477698478398308714284174491701743140786649256811572935131888545320784910112097563110164750470965210452552317297651380,
  1060984104876655835486629128233705610101955568845206240254180001328130315694021054184865113754461587632333090471060548880363351602356855670136922962354264365396094478827876197646866979711768232970442117725547807177371140895031178389606063935995354415864856612135806047852518967631135466306986547122201353358935514881330463402887755980971112642898179571018469419432846940353215307676382638726580067447518158658095425,
  994439966320582779381155798605387710232162444802276177076153881553259026014145093686798678850282685133771104394240685337123047294041268765471942837935487503195536452458578845896238763565835258641415385573264636851927890579162417490609478923964499685107366526558811242338983658669041852254157909157091263821689472735032880508995254673574308823544610523027269730180389244879904382847139122961389717983544740903783657,
  528250225665071749743026256253025295610210400442400803164034259003945859153832835620693272377473064271313681445399822898483593263568976083276197686836663311421321161852582327476726983605375931528503079410959455967385430481886742897871158932623333755691889519285610416757075094539203887428602892469511673892006144178458092520082779684898238568595845581074613697760649933511332382151501277450193510779921752906639524,
  506467454666030586224721387596423112257309163327407893057080123666357185475682726600497412710236698187006356205067492535020766049080188280739612549718349451679545468943260487521479650118553255495164377634537486238220622190433297678302452043778300429423761558045351948265882697243964864644573388394538845350359132006763598787198871866038626333546643978320635395750681955092707861259267171729126698283216094888990688,
  742946633474087389972118321942136617814948722389489722198703312576105531699070757169328258499008127223785927156404751160904435491104499150930604194200303931009784207552047414641585707045771257612205927891347883226492060215617127843746583980651173750549167168074165889470335000347362936080153247479153561627338952579753769957208768461093886342119771815260730544069177673454766229110787659154843398375067559305898155,
  486824248171587746228768123305350144750278389040086966361164655614172301711687970126526356092089257799875186791638889500152475624849872804391330555673586562103239191819139354332255460539999536833222456708037292841680736971034455265856639538552953869151555485345054298081540247963868227211510724624654290481649433605711012902037757722862777522424839006924969337714138354943460172980021151098757582508300031506974056,
  886536561156156056324896326707697849564893508041280780018640322755018840895012234182322680866101505086212935656913278369955921485217004493693232091436157250347887857367849598645425291749042417858391010061898182472402652954832175984516062000648662542497621321036171652390311824620558154229100803143255810210797054359221736633906474549624802668529476963206200775189559738120389538294555338236666370482995832444038098,
  463291458814133282780065564248078158662243313911744524782301351705033437953914827473867113085396746660237988372618577615508131511891417514862274539121535490042779281287568850002341186359668809542747109822545446492494585357977438906276325570917652471961993268166732564823697556149927939132856234880063374648454982512166408186126802091570365905359546849132965305831746073786942307678371757288621116329267335188497010,
  675389998248976911010626511393879641930704335743846791805350026057176357531999631165212112621531079457130848975723662094838384755790424431203955586559986860636385716749366243685913482942923195087151937731660878307531335544600837242814743390224499635019753157670166220573766808685794933629344307641271555891894434386764546741258536958971518849385153356571089286277146089885489905973873498595235071961866989760498190,
  1071543334074010362315975173067483625447318817839673083217051143889143894374353729716256161290558893766182010702214108211347533472194489757212029300132163983715598692598499696086129538720049723175906221555292365111780628061350921190982494845948157529104155616798606148619827157809803716043848354851948132614022458038751650093359278627668589759557637745478021311107757753271847852850301502167925144373888161587188168,
  784363222589072523679518843568154321779219703926490894077993594069633174764012792336925053625214821536583214037609769084749280083815712197580881102950607285786396767926870882683707070512483897429798264698618532717248950956998297658346217250311665689417003447300924316782335282171527930779051905992037115578332573126140605722164639427895419835569723757855979767076576829840997781632969206392119810272456129706685451,
  1045740057218506513837190460252110730527199629185094660751348502051228955097305575322559019230276224377742059639601419989444222167009168736436704449983391397362656525848146347839147355408824197744063280919768140748036312501094852251284008316684212689481981299547118651712623626200454621068643892697986133265117400514612051404170075425405898149566288931442711810174569260590372099816333302745691467699222806694512481,
  128693143579870511154594280593763247463411784790247538164746231577246009909576]

private def model : ClippedChartReplay 64 771 41 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 771 41 4 :=
  .split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269196825751778493621387056099554630906719196697805635574870517643361047806073653221088581844570902584906670474883004617923536639822960534788272147935661979095541019367483849624752364830041145409362554939983017873651387535234011588412224334364928 (-1882676797833040893/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269196825751778493621387056099554630906719196697805635574870517643361047806073653221088581844570902584906670474883004617923536639822960534788272147935661978986355454136272769803940972304102689334764369898851868665687991461439853126821456119759104 (-37653536080921071/10000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256154632318898958946392343656481720891861979433714502546961822971640848062008554183349478828139753743528167746066029399012203455642297877304977614746133736559281243533239907074044710653687681071704749201436862429846521861742175636801042945835264 (-937583002396419981/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256154632318898958946392343656481720891861979433714502546961822971640848062008554183349478828139753743528167746066029399012203455642297877304977614746133737296882322039556293759414590738826495610822197134506350700258257641796627536694400908165376 (-1875166001662573173/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3223686142572284655603939681238275107999103039521977084883666349079480169254663762815126587426994041029464573438511298208553960736831348571384633959329021056461293018492771291466238588005753567695761198805981249943235738842372027730392218215547136 (-1856467964106736791/500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3253250581798722818907379466162170764407617650030495471924657193600086297152056206947618147184420822413210965841143201982773097833672149059061829462754897400259485673562382329019209166849373072058006978486314291610614327121849881678841309531992192 (-1873493691026722401/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253250581798722818907379466162170764407617650030495471924657193600086297152056206947618147184420822413210965841143201982773097833672149059061829462754897400982303990367655952851587333326018885914176765302054269009221296398058471869348003168383104 (-1873493697429985269/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268886815174512142390430457631576806008179376346437275164349854085023278420718264621803799036549295833469320580259056203455151245292327413256482226741377348001275789631700569020023002442734170808815014840221522218516516524832414245692303392801026 (-941249143949997183/250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3265947861766289387096217825852340175573365431162611122859325864939215654449107200215827537679113610052971800111603312323438503646481600729023232095057093898157766468192275766917041058777606383760880462484832367275077336318523825689052450607321216 (-1880805813713229849/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260360534516300544453080930759213116080791330019409320381993575860510210958886957515694145253393274216912517615911187540333079576382509208239490192893400519145361268874282030946631109828693678639568998100950584892735961495087897858828814151118978 (-1877588099706817629/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3233721400106043815434686458050043149364373724848451692802174449033793825779303360247856757226406960591582931839051581556096371372417892345720839181033075227372461838092060394239309622037914558372015586705821779814223528329757184232972040344523014 (-1862247086028919088511/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269223575950304064015989628052824165833397581689250715174245537604454255428493975840433505203989411901960033320144058024275013049876395856370338650131150181708482026927967977186198254409641331183437276219589818041166027374973460078152008475771144 (-1882692223139169339/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3205718813025851088702522811741510835211742434257899458860951674798160216794537112218795741039344456350007300500745767272153992176528733815613503899891377248788483102347866056903890603958939719233253208207931378916352291821948140455403367714754690 (-923060416435776903/250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3235654785681470726589762224919572634565829345516297917017848773629266897705409508054478213809855872082067919653186437311881070107225081664157671610617234195857740843166118155881941719115823941123969071847346369016277318120194682296446657142620416 (-1863360527749089609/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259823681213659544363933280140583496335198000986613153177713277106772866656994817016567712368177979435439247051206805173414036527051450737593692731940746110620729747966975924154685192307049846313964126341556873207242243234722880585625947877572871 (-1877278946919684831/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240633578473665286011043310810352719512067868753981688936059405277403517880514146457243360298301101722687649823859133421802411371661988270101333622458572301158260934727309532158703431678560155965022977610782632921360979083576826189923806550589704 (-1866227667005894661/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198332424225553900887692118287826544065296158295350749800569316629998913612531579983380766355348934968059158956062553628378166018347065403275797913415381726042574507031367387669604042329803377816894733909775424245723283383439028387197653980496002 (-2946987449494287/800000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269683017772888384959285035206567688656209949575345800875685937160771816833840909139265893706418173090623322782812729464178051940334989639913351764076466984172412826680102018100581100826784212724074652604005514074966128124536940041758864509403400 (-941478408710440029/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237881407610356555948679229451857588156390842635013459471436649029651150994628372179400088666945300895077341841318314137458674084302078932844462697014950222141708724806810959109198607397023497543383638924265657800627513237924390785908875309515016 (-466160691892142259/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218958546386304480416011392076172277073274437953717354162715762620009302609462242617519349275346138717109471688966979219519046459727902057606958539014816385740887307528134894521912817603551429102825572205931149274407398873237414624180053322915970 (-1853745420355829721/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214326802907796824220303710702316025400764460313420301942398562121166431363169319834461065141741112635090426407329177419787650649945514569881885114045243247169094634663465444342908820045895333042524146476720537889536460130203429264624070892093569 (-115692378340603389/31250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3243098998669428108954385802877378471733004788061587947465921084900727160077747904168047507499496289773805830221496902373593336728980919061485847499246567844362911401816252833685622174355157078795283808362650655507929547292154274022934828373934343 (-1867647465033595587/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2759634534072680365614351465392335081647607515938429614389320440564262333478374640782219399933630486725235392059064469416061543349462063159479013404907208748369262099383436401272355962636475636235828724688343448045557255840392194453214256868184327 (-1882384991990341915611/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2519172832016549518406659012812851325131517203287111274314134595990160812552636615259700685583172073535322465175886578241836283993281664607536212250667394488085455886885194967439966621928649223918385297583522412048297883906978516146362200476819586 (-58805963188846824819/15625000000000000000:ℚ) true)))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3190956949089503838904521953531788518838209863722044109117604307973448312463569183027106996989645620150027707416373818707090931135147136535580709032854120925064101154709468759937688528625580704486448531369760674413814679833749905354177463172628752 (-22970247045135087/6250000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211899411231846047818752721274803231179419232892357966609503932578121072578078737123806621825039202814666829494013493584367702642826877381002554065042688352998832617345131205352508556095399315865448327724787237525262192893996472003512049109729544 (-1849680169501199019/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154924978661005908786308670649392258648870987286926716978449978952954665421421096396727206725259287163628428272265704199375176520311724491379797056231804759008798079950682407019299869343315738948032068569070788123548827351431613529214412291391617 (-1816869519653625843/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3016919454214447236797974027524753455574225986968527815813837721476939980522702511660367340421088940530694771268107536305209326718671735949761984730911611346397746124883855551843980843538825099816511420611556816430343949855017488673327430806065415 (-1882809818903048130087/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2543825106501259299638970770767726235930975255900239626776603641916701914590823067636027151238754745559683824633095717712908220168180165780494820845627116670140332571780370505920832243228188238356108682181999769151015532356949621763275067106254978 (-468144593689899260757/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3269516395552860585011080648406145331690019518448832615231482054819627573105003615297192593895833833020558212707805843194186483891512081047568693735985175519924183180084826455428083596698585924483781459723099995592681539000420922939842908557295745 (-58839401691220881/15625000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265668169817147441546402519349545291037662002757513002879737453610226660429003616065170527174598305505763227797818417549906589676986576753207655862666091270597855267269762424224888400254874697584037127578513725739248530567766094135763266489282688 (-1880644679619280197/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3235834874165021160681504646425658321107275961189285446731875191625139418037787494254954515532439966475389278085171254397235397458276411640066795412879235260975005169669831326922753985401485294953926464157406678989465767705777956502880961817379086 (-1863464256344992719/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3189834534722544516827717995707920101617572665060719810185710996175469278476299172000404831347596866397142929391185703702366012442601649396595182194776281383877979256094738665067209088236626452450952241595718663598461548884402372863365198548730127 (-1836973374908272383/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231947786407691849159009822247575925792190332781671458853053195202491446909175657657270573982043178256870539730923798346644330891391296871130370953952809623532906434378237836817571750456651753604158415017923080545779108262704832155834779042742546 (-1861225693649864943/500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3267191316223364796165248971617165212906327657000374198258706308687999587443650939186223693283804525131225096154443489500982835560038768169857405366985863590727939374417940914608900186279571237181941833400255249110072666453646872998712774590628116 (-7349694673267647/1953125000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3246584130181725578557692906920893822017014964025587705775791629606945540694324235110031379969303856177496590801420461287534852690110414572209771539326287816147219859037565837981921219984868915425672861787351287298855053985150259596375338901176596 (-5842670449073449611/1562500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3110285070444425506601047890586974010537072041055407304101974437687874722180075679631111395842699599963528116246699475303988946931109495079519257228125835110580323527947850451898007514641182843346148144604145698389746027162479889623727831481016449 (-23046618534067006569/6250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3247792499422234341405589142615511811703980794834429703307120712026816116799460739855906694758929149104683902337511262861330718188801048904510442945292801448426432995628448382335592908605561253209563812003516401091633217078821676488019973744001294 (-37407007441972515267/10000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1739069242846079097902990652828829368876374603700917907515349296406092365980940502991478679238691746165675036614565211547066635244030163439157946793311539985020714644076344492487123088740007152256152663661372773624944613588884059069181949737074965 (-469793477286439009131/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1577228874762260114852197085096997131368224958508809147408990945772948996698228637564002561516873045946126914713642980925862056406020096034048236213899255319975843746707333227342030373265333754091210395036579362246406819861529407157810250512888087 (-374970167075828286837/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2670779256574055272015111345896720741966656077464071733187421224141599217333058007953074687577839075436045626221188035395332786995191768488147938261947337534800076676184250501828217250240741084937699548875322815950082480644012668878515156331151489 (-234757422206955741/62500000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3056250685252926287886983749063386827851601178206273926340611474728011742694381243502574014477208057114837167450819774753020648945239213845609305086209024890146029243961784848630406801499118896334173154801847211351245879500917001404988279390437505 (-1859314129494717011781/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2586052000948010426581909584644819203409387762778224093968233329279567597039391317550148908947986821829940257312885848760078483124655217361411296734521608722191531295507188450518641869247721836829669658522715174941864774076196028913654100888424730 (-1880197251183670530651/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2922900033959939102517156267279131365206336840224600510455545984318754029309186004456740812083862767609502584038296483555095243078374505033730851524162826872418754467206384403247885996565275054241352255052104714377942922073861450602390195226882332 (-469953324187345569141/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1770306363911777603939631068694245033858243185821897638107980546843476105237886000292006930782267045927701200734790855942420499467324554887628235194306600224946876056556389162328330222526418625940760660944147541276091471520680238547349752940339485 (-93530119973684996061/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3117078891555862999210282102521493695702337856867109026892902319458417764296409291533275806275554994651152756567975557218825270101645361470044979969664759010375363345625110523941692363449090619747385150539593319913918107142262136210155259979931922 (-5884256702270035593/1562500000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3189775356094453109107278882348544246025950207605065533650161126979625135454525083392617926308584726473035965748317566000638602062838614861595262037101225380955168360895222214242153480364690015552250568037928723120804743163144821607713188587213068 (-18369392782877487/5000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2852585274779662414944809136180979001334054364613317162712580407054870229115020790224037385809234435923497429958917706408086565750498211742544183192492555906369758817360687488076445117297292340906543293358237569408231129687527098796688034806169869 (-930805925547903424053/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2376171792647851055185110654892063234100798015829186948231814463343467699104662746825194816959114070085843918364239969070718846970860790515608113522585567680241300182068915145033606936356766364735733762932110903901803732181129859700472630144839958 (-468333264691852709913/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252202036529152838249037748358435178791740356327501581736709715009319413137826962569805932417006659726864138990655283906689423832255701452504050853012656901912790799781672920435870553801361013425709827820781783104472076765952943207757379110392079 (-1872889773717529141701/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2529584597943383290643527507653390252087957071508190654187759610189427692283850393890750411577565888010064095851976324013008427527486472980387987660715563558467403351989944312774912134108279955862946790924118394252650041763081667883159053525426450 (-117224855254876672659/31250000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3250526203011195276207812877141339768313350625226378412362609860234393339625645217240995561613997650976258030407362355343809912854949149613888530052292339686102356327683114689638890470919931885298882122479132460462090830008697702609810692212748419 (-187192467610312487223/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3238211786887960666984548510835867395767358156580902366056578924772724737180692342781930361326407006385363509995692794467678853318036374581750768364719515892134489585690151688672653755790371098584169590540514507042728762114901276214363794645614879 (-1864833032222473359/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268546147359013584099002980794228106950376436954515807785425581622688715066891035027757694635400173694755756928507759250356101463249510807394621712838587558909382940543601567087455563346985331911748901104079957859162734124233355716196982898602271 (-941151055982855522169/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2997393215825013469189621401824455439228889254308282631857741549788945733556604380540034966526848896467463742251274186469697696658919648772574767999873836148654553895946413586495163509698468637711723751644550984419461955324658667850607585864352015 (-940743929000059923/250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3121277761081792760677490146902450823407299142108320088206616705420412102377197923564243949279070981044836109404392501025352105373212336204257207137310951097143637066054541640384552036058918950355745550887563576550443978880025139460021651619262595 (-934058146192697090229/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2211185658520663732141392948172506288793302092216949914321098176090626550609422995168029706002602499504251788053259634244772049453066591136305385329768470346308506556685596066075515079370405995611939349259365474622721606860700200602133676516122901 (-941027192754953589561/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2049028820220596615319181798809743908794803475981525875433107436468351659689044301832328090460115514981030917725522121304974765846350144406678218858336644771102307389282648967918497213352868512750638947428153787148219261592059587391101125596995872 (-235189289555292322737/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1201597924664299434777935920970156242698418261666320130670602963153079754389016461727239381708366233518306589687493801365027625914298492284662255915517056363058930512845913785653719108757921964264224674422455728193736939243824904292396592786743573 (-235112125051791457107/62500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2684723090583530415622945464442214586034185235772461880403885767839865163674406152238496325469444560113363908062087663874066994685620364942612320768063963148635619743447831344202001724497058552744897672576288969615319802464595429711346060318810401 (-75274365012953096433/20000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2478090908579331151946019324797771467896943663450704609527383130695392905999432079272744961752371948079838643426385385907777621553762965535366660708106827256345467063130411566275230738986278762869486841971353012969091018858814895205912236372324641 (-93782394860730072837/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1983986897640844769716317291258981231996183828494127631142553046399957300337593194322453143561255572671229068752036773447982269203900028696868260789243698990194204090869963974004779721421628304424611455123389862974415168679273529638510186392596770 (-188052671582779861917/50000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1988457332473325855390410370785961585005336651113227563750833794616276545041448528712074566969316026303490591996034096298168652891179216996490605169632383021170683341542007628195302595139712342864679574423487224442614879617936513444807978097324312 (-1879214618985815501937/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 914447488816290970079265731908025218234586916750139168875146838409556152468694408056573730985310914103099913932952323843906939017990413717155517273588243563248778588722010556438034330271983234679461811326257683224973139365113672149615318626050327 (-1875614190743588191047/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2188911416776942572672915643663991378814500313723279203594229255662885280758303305456176279588862731901959217999964280921493670733388800818610925826695427440777326062630021876100645171833100584042472982272261130173654886251204131267682932008689943 (-58433151100311156519/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1178526829148917382244131278784795962185150120368917011379044418450139747720385518418296846211386221254059039158467300683857310729624226113488718376637808442042698891871279274940043891949365649865812025696676240436962437462225759037077455645032727 (-1867888108930198253103/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2149642750467634482719187629058563921308130910676071060689782441628754260189458064432623848037230145949483783349171484036029214703037513107891395815050044098333534308463814278082282896427874245271019801504546103445970543155378226084253255585489175 (-469357329138837862509/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1135311583891011447150987554765286253108486335823763038420615050528717974250076846355415130317991475056990563631394454883998649555241054921678160756593330265831195299737466406115161587821769693979557539499753419192192790671714776665932736830935319 (-1873940298392517238821/500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2689741839368459314767461272880268285496077133705216950477053992249868515062203286166504340936972212644937112046796599856004003661462072720116447547619326122500174182936595160609291336104483996301256013168831241779857719551615202125922240347144480 (-464851604808379299/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2271048331124333026169452020030040037120998132442560825590575671830768770098390384273243916928075132700167669732982972326969023076138139007054537205051514327481073490732020577501728649949324360113520947869086392017783554222617607460934643572461697 (-940225298303607087/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1860644076462875327010729395871752150678626001215311366158069148070467428591106419949351494837878254794513876029167128664619141099485149643011446692493953756689087528790220272787064890212332188376473726614101419488520162731070977725089466952876318 (-1833565961876759229/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2583914980463066355090984230647629953929330098269637059672675083414300545241352638395898074967399584698024650911028099476217006329646437129823098561856609926156386444999431175709460309116411817201155691301082981390111804818897719404024157039395105 (-1865693758615992771/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2051494136228634561911372933291900966193844919266612926965291110742952491802879512421382885378668791275820704329374656289755696410186210952611104252297963046045265475672107499865794765966295492157657556490383450889632927954722756962336648479015192 (-93695865343299331083/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2325748475881864626223041361351698418355522631758977992818094409999715540763754082340185769557841343416014441562821162003990903132569342794994596373302106290929342277505543115219744411350364513609381265597085522958880922209194100249352911969087768 (-234014763446809385451/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1395630138036562238094213363016928085148388588784921972749812234046547524964032062064459862337580407809326843656961794017556782804992427653129495017626970481753482001848274135307034859263305016355046999732246989707323764778801423348565560030376216 (-934151166437808740301/250000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1657433315176821393030377353198020525912458497431417752139571950023275086383771771527078034838163954349619012829450371493287953199344367338555666267807501136858796762147859811208348633713859376834767163132131113990994289146373296850662822097355019 (-366806245955364669/100000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251106606783100680242484823904728705960801678158061627399598551158888281663490463704268397703096048304059964609350175347579836473119018061723646899560120294158718734038911184214677708903149462330844701108379081541359853244372727022038692210897177 (-936129471586743945447/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2947390869563965999005019678615435937794406933689128400667621521184243895512049030807181958208559110152284839746463445363942134190950805907643851420927579667706003846881597425191501473877775619122994192096483532633329770249992611178852959915565338 (-468881691342293979021/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1636525677781732860403897646471501416798672814651051071239005876242740136236040213107303028334697344997623723361237059498953313397353010697297318499854862936126833589960358303856439121114146293827709913869502559792412783645460880418860536552526109 (-935159532285580317201/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3260918043035524879129970704731980674250693593351173974889806940057597077893712455121206052072187635205294429787755482486662300182638922879928700483980295229388333067841831449284213844090879648943696333995399520180420817549906476392379168307884324 (-938954600414756574453/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3252929318947101427793335923700682354533019919348305733567623056493994516140637942644639478294136470491091182259800998719085250279579199066295490363815959138126356961181820027612906678451570481066486198067007889592034206609685352996091927715975461 (-936654302337231572331/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1992661958371090418223361312608045099623465331918424220347220801676814320052132863568722901442449049419236742934383582001985676304117160122649360166281901379315361341521381106363255526773425442238736457809636464069250921117741186811783694107431205 (-1881840188948714294793/500000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2617742573042075750988993533730709932357145497284057043273871669920005164765747192711560482405817212996215142694884614526124009355390565234696182512673554540904941786603194935537465470172187903967267791199094145322562038393385759303732901315473689 (-37482139507344887391/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665179906991150959864691965044254957675453225455762688675621212789344126825653131638986298739417966620931372322656651647586485556179696846226480482090464451447396347925119326002053149343034982469469670805531929318734399823326640126577778148974873 (-117333903194703387453/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1809441539697771508402844760593349083809428826581766456926883534745543758258943726240904608563267734562091213277192734922457224949135894649980168566943277431694607448213763178964789874979535194751029150917817493671630508338764867514438053672268058 (-2933865406993411227/781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1129543126280217388577610512060158137673132218869844652581686243615919457194152724688086045578428448919537412773757686582926031440983290309606873637886840199092791653465924659024933034584856949013005901670738858790762255167313137230504828358635802 (-46759344174940764543/12500000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2713627734991221190597550953807699995770941519822762606508465175985980738526121090298592162826848102066000439119028313103956065665498791566159175386742816696569983999408368316664550546837293553480825101480342318693363337653619614982210960683241753 (-933238779077212617417/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1588320543738865307983713901236510532944591875840992101882731537688651238190800688172052018570745701617077828059777343826742953150537538154269128053626557857151649536787982199996801706787030719875306328368703518927574950560162323633910652763750681 (-37469705633177329191/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1423294818275982860019422627007315415761294179501119308732496321863358215830802826580005154835791773272975751101394938005149771812265490917897081385398632569182675467906391715658137744483004221609387731761430582439907068419560639176418366779085082 (-374893595053873982961/100000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2574746304336268334055322507324563399547224734286083260871800233476817613638202616193333024704166755994507691086865737360535921373503989705009623809797220097420901042713914295466011737926217525566150346298475080705638677052617488420987483765965081 (-117199456353468555687/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730281763560004625342134554054388911166125613096389404631595917012611094377879717320058709815866095812219160361127379577904654110814111421072771790414750945723400262413336882279740215526412840235525681037532157203372524508589604095472732201705753 (-939853546540372320891/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2784394017726943632363885016318085959134173866409412091945455708999662179232180235258646169517455614294322110405718879749940444414553861312024065033322668123816290992646689379262342410195356234924827276935274252465660364404559716629007988088426779 (-3648113603129299311/976562500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1251901347405150811128774586798264066043819708304964193322285916258057436381922407622417809357205229642164033302606838423808139168431106062770693683342835583264752605029855235196971338643530417578144787913858890386180778814336626131268719486030106 (-935102964919859270973/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1820055351671307887290178405737398451097066209323737252700000534485109476486443316561133785320409407643894289835517216569672578100234257351493147307188397785869155750720405724226634785375264466043683225463579529221844842949568362993424722293600538 (-58750552574920429341/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 923593425971995670204651400556382214099051151298219956749817269423727883118430574743331416780264244321936920580736464551226493956073599800039677330543492406915163885616671609355081304452337049589763153256221634183170318755569082189790847676047642 (-1882640318962637977629/500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 982512600580344198390724172481418451662134639873771808405930247599231702035020435130078650770041242863519318503423729077506195860072251534279983937967690664146188165190339086332584354921700417066186805432956395500231495862342654697859155174056066 (-234158255310984696357/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1275962955626991922069352714345302730298299322757270143266315038853529745109463909486220907834731958823166848475757827898014597923465186463328662192396976289371518061704969757049487530476873813637230862069015541074062321729419009159721934413418781 (-938679225783942109173/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 827678414239490484288126612748471096799130421317039281686923510481078859926591704503329284279430793621850649191372784114360758613963485394476562379412508336482727688975383922553332345270843784716547343514706824671476737490613185116460640296014109 (-1866891317803272474243/500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2871344639415451654479476575898143534385429576909911718192530783121737655353817361533844572896339682719108099487292795775055005063901040143146708343150371784869597172332940271284133799245453839044257515404065595863379005592298367898728305465917732 (-1868816601556463313/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2956465490221556291488483495001663654837087286019830367843172833935945121842266452068408609220629956157976477991357893237641312012751158551100445068242480893851095193484510021240715318743597321751482290913225040360443064696015729472410794308063361 (-234351953283351678441/62500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2593102853178290502667497506353427526092888206774180921366752570212850446015671361395955612933057798582643315213929441975055766239770270275095876324775149582210973912169426724888039845516468012865955487585689237854059795353507450470877153526862107 (-937104776187901452447/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387798737413664602293269680113191650117582791615814625589025222569827922563223481847321074601707726337805093293808652163101142772075477861594196239763591367277523599732775712159983958188965950586015732116361904289287006924558699980298795485237543 (-467044423628763943641/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2116989327508233832434418933432588192701800346154193756159136859967903867252687214722449243085385071220184288502364494650318308318568732463277784890716176918638340392387234623199981892994604981972451577287682942898367730543657923018451980471824513 (-1854349624783042077/500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2299086315984269232612444816932195495178316221893546637810518886827621478884091321930724532117029628284681927789186511689068778306083677195215689674126506930867805908874340242593402063528747714958178663345786764981005350872107352090171993857032321 (-374102747731088973/100000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1959595665502409607500849581814739161170314625974291866984188865473739368000213807544480769499660794339333564666764956073300839726979061477657738132547938123648037472614168691594081900081831912798118683191992522299398377493300291991484082809635099 (-94074374987387761107/25000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2607223103053992358061250833065963351732141164353391728542687892851003956214573530006723788461461455386687032084558569701608503694274895174046347052113550294155229257316559654259954755719339395820609060215440331912083477203765840135952919467667739 (-187526127108673332603/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1436504337196037338947255236107519414674036932473708366775247001984804950528298397763755603282805847850089848684153015967937531606542618091739187772906967559838935482616602376473021166298528421491907554536093432724416087595713909478748144417538330 (-233817719751467643033/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1186631644410494840153923270484242133943705533295812471946586015090695253682821068042490198586721412081334237182611003101756947620622213263543536463715787295658278994385244884153674411457427631932370833610801441253057240908211533147434881256702247 (-5884316505399682671/1562500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1269300931988329405104998675733604436684576754521773368099399779164568401437777024924716202727960832761735629805844938418066383303610239375857543823757982511748199613256643944373656808463074560887493975184493031097915270897613777275597618071912577 (-181841541668676771/50000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3237692775733313932520727499977451154758556462487032845137144689272918027768002673459550863168145045505666302288949018276521564054913345652737800296361061121353052560946659891325112953828814451571163250038863108860967907462027031068413884793557123 (-1864534175439687486381/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3158181027411830857834332819985155374526863754135857285538426386889077070076267017155350726314251744152247308139270530633416166016638903973208956017425941530322442951804958160534757154473061178427253506943218519354136607045068968901673911170887967 (-940367154150341738379/250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2431071639228261303324948962218965105121947182919720563010471099983242601887861344245414052067416088879459671920261645003752789845076117739485122025487961665038267000537785615719962036184519662284942891632105988036501794260255242345879040010842400 (-469756645618508483763/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1866581005625825176998603222072058592299804050358989643934661214434139912829869028464867060890950353984846049075008407461551476598117856800040100537071803949365095143970238488012662539202467922717496208869690412147750409318478536554837902950027394 (-939318900162848803629/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1792192636612617369090203733636294038584442831492217306373750414592429075804510583149631733508598350999820523496908810360907199232907242873898423162790243038576866022550917702441320603199309542697288473450865541553225854263149848049749649791750421 (-940733350176654633339/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2008609973515479675806568389393127614811482299008019192729185498976235261369637926992077813238648117883670248110792371035249917339762915623671468621459318772873143610834547606090854835181681109625309332654921575857985958577532746561283037038989578 (-1882105025072563116651/500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2526646998975591544688779831046445420912639778142919666763667507551201402177348460760314995886746232487661253733056378465095596299733134816013545431474838792944205305167584902845083494905127908544893916314708241547947095117613581524740497307926818 (-117424391545920478833/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886028478094769907256403574750437983698297295183769152485308847160475843993983284409402407383747641682959777136372543941456498519205244637054201881607105765095813709504326042557899185265874954415663877095787443652235557151501169300684313966747778 (-466920835731473579241/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2446525596178264305918798425188141852141515155705090804579917963296739493777077510827136924809176225320351873776990496067682907530600695741413334814229154297135888150720254702200709958503272821162300157792644601769876044479457188955614023823761698 (-941204417624440293357/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743919806595097517822288041246128871746933523535759988966385698125787947097526107586043524693592515427250951865261422885332515085230344800510209541217487743913856410058935625097190937494147038441888907866192102419145969650357320106790721113506071 (-940483031158937368371/250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2883051979709049591891389196916200574517360074198705100683638465536119090211995964044924943063561243701399394844133003756768795925284421750454489009324163023259254006159683432106520390740109252829129234536957044610850096734972876422820882059268367 (-938198864174706532359/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2755920215611183523232340529756107680219348933527311211559261991343914129593725501515524837838128232218658003565287968662476048071357059904434167728966822145621091758074919196271038292305559827351960950832018937767674803201866761316302150248714509 (-469618963563945917499/125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1891240026265761777245232197204915218465650240658420241152864328332106491261613020493741868085619443456151514207824362869925899670209670296543370184243390001896128040753943891356332325191114910068906255408469343365551152118923964003565076654694677 (-187499840006223274443/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1904333792622771050456647396946356288586057735494564360600827255769648581601347042251533045886395119042125712956988306092315033459492891602099370508183370479802675474680927597245699271025822240435129024143491982374631365203679967454239961543762200 (-470210401652073509319/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1830023668591423641182415933062409013697227001233855938805986380487660468152035683800309643670058926729916814679284857038280076958586976573588310243167870681836465348032970325588271324701878768933918546929650727584600678267228756964629271165182230 (-1868519134834870751169/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 916196357929833946195610783657426639337788233619367127766067793245261023159185964163614824144815656596759731376496855967748564777929804589310177083529879344654736231788221101590105007657399918077067706671532316349779916456719292354272940198363406 (-923838520213568710767/250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2940935372044202778170733646552738794220144933088832603790086176806851997041946696031386967391253845865831667804926366992346409106847660604135230050114688154375291365164132307695242927816034381072461959203447380356001635651169821499136718617182482 (-9393644951928044583/2500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3134357670471308331126920074905017395311651640216146895777156606292149593042445261992994358852543026883188506396004199047658566651136887329423388659514328876552095431264698524051777460414982479763776907266691821038837968510613685100797735864275228 (-940556162251328103237/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2243996639367973444702829896692672602260528484329090854440882369370624344057644317475039792930984846929431022813243728407927847346720179456705077066429466493517604951139599239688348133104747332083433403983899555850457758253747790202363892842336541 (-934815923327410604007/250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2167753572559032194513982043006771175199601067684068393790921138417067775581830950599012655239548796298745704257976040409912828398651380276482169198776518674474963959204262586885823168926964117939778655982662324904588044724044026696106355043463449 (-1874797684211181441459/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1818512565878831394290634742266602560888607750046476182775952174897111969071807963489239088945939173185053835969666446481699184862394642718694704958416252950184897386753279098867356269164715283949225764546325341009725632696326425664620915524423962 (-928129590346862804409/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1523085795726118687864636327334711735412261911256078254077983646704911716877476930305558565874549640476775458460796326331096992745900667356687069877169568732068319996326291240371024156271594904186655867049209365776666858961579182223257545900372098 (-461112673947692974827/125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2286595952839573043347891557787005202895926437499736561182832005764212704156046650879753922451569939954282252058742730983185642745193811268160327389321587373626270616374457301666944527499967441458868148258106265464461923368754725009185467773837593 (-188293200117425682231/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1456385491072433637575839609692220931266654918689304340158642763334940336551780193367468138214750214445277295421369690085561573873782828378383804659699560872013181178430035971345015128849213635539244692757960145108930513478432397942359409832460570 (-470121160578912513057/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1223938924693143608824036070709964184673096479526515117860219469040176759930486798961566254870207061411031505272475415947400575699826649443486500408206804698971677265326942641270823986903701605596349384530424758794841224775866342635644644936802589 (-117326017823728520529/31250000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860297901395474093363405575645233035401288085568154299876578235459374714534704661100916336682425585493124052428360452214186258735385857456593908115207455116776373409480454938068205972322899752398163441798554903053219467834999783644729006717653284 (-232359609885568467/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2488810757610509401960314284426899149134487612095368950895462622713944333991913036064050266955445062079061978379038998995841433738373738029095099645926632017459679390972024100983035663105194058266748290068394523719953417835389340859546565780246821 (-941280284265269409789/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1473678673940930906304019138318456167273358362081547331668730449870238411660049683914195788840211955531212956904485887113566033614998784334637820953248601145821708823818709678197984083032575324192213949254492042220241356048553582222538473511747858 (-36605626977702291/10000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2434543617040213156715000729799897000697147819096826765060341913170859513532042406658125774507958656526559896981594165781602154014960724969492410762132206399997641575661120949010454421132150397345684637759256846568071548403042776762044999013032217 (-469000092777723169221/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1994001473911089192219398990217865690427269333826876906497576332690864563517346842672795040723510830434346349989823989500171638367004352810763295265839805242868979227034731696467359164369769700416507223676686009941303398629859361735587243489415450 (-935456821623787560141/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1211848199616587542188992452132200921428764808136143276056238243016719777538173439890325817213248911794556439417262258272926820676453057131384769804750630566968279640514906229212129558419421952822903102187651727987609344437712848212627648566145306 (-467832756002510126331/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1565840765659636561746747681980743527998536519951340740726590867760766317570221093391041855448370520442617203670428505183230041890553461136227350358321761150672053171102952078749281640346003010401263819486419213324807942331347055552398318326780189 (-235103757299709872847/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1475406236664605736120146676709580006099886739533671847584188196779257181154912025319850793901242967940305289127371218756619996754008557280066875096464569838212907442337624707980813046646092512864262043588694903858949530543018924070360625218224402 (-904162440736599/244140625000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤771) (j : Fin n) :
    Fin 771 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[417318641308374038725634, 692697799686336744264811, 676048658726940018778924, 741188215267015388288285, 408993650112004959108640, 743515945732257318580988, 437387563863375114994222, 411768083609659039339343, 412267370701758934403412, 381741662777353268283448, 302500019637453399938983, 310245562435584275816429, 374839932517790958003507, 387148090091973164232329, 757041016152501642376199, 869554081270699774033708, 311353447978393388434511, 755586587700546760692879, 423098059462874551878565, 418369047070191580183942, 524993945722451727024931, 250683472517561508557378, 1095521939679500682207041, 220635942318867817236518, 599253998459704128135029, 480346357233185185731115, 292689631830742401628226, 289423459350283856952886, 293922267092470164829353, 383789360734667091454959, 372004971894274732025412, 763446665384682542761044, 858142103326951448247445, 773426155815557637400470, 387328433491270354240073, 362083054958221387916910, 258398539103425251800047, 252891735698824961336340, 805384437883128468901552, 331769470051688360319791, 347335657645586514836806, 954131465436256693489401, 923833787403562588377337, 865859475481891795739199, 807685668787512216402100, 255493232015602420700842, 486168447666321739668973, 998549513398646571356898, 689275604623063249701345, 1007932006864325091086812, 249404131005346238557042, 967672258146042399075176, 799176279367935527582609, 197075707748686457552995, 224293482117612625747870, 437358596592856210500208, 198141781464368755692961, 1066193381930030705635321, 1070679435625362565442168, 708850644720031420010315, 743634141934225710754468, 725293412106422062470352, 406730789312546197497713, 200157517667377943053991, 192854984891281427620452, 1249179930217421361122805, 1185156001430944963659913, 1245070197909533668507759, 513205667628796196791780, 414016948810600667792233, 341172014653836247157129, 361472332106871419346074, 346717332976518018552613, 348505640327789695314796, 489499638395040127270894, 830239691043633477511816, 922472420394913121724748, 415754416608741917502853, 798747788754464128675650, 112025123252564729464840, 95304572409617234230799, 477979643293621280811014, 1502328832271253976804866, 70532126817766403633565, 1389236834350779782228912, 673107430027262877827797, 1005782209054402278450246, 1119668316734443515468781, 192118104213602606647343, 195573320025722245859226, 318282630984492594884758, 1062835515895211840325091, 1001146293461293889063702, 141882668589468032582204, 1225734965781405627786168, 164766609695620754565304, 167514778292592356377606, 1059403506423667481380817, 1154724245688840851223116, 135573232621550733269569, 89695190856552874153451, 1379465626875893203090726, 1285782198074193868945828, 1048414741566950229433711, 91028417827060282767059, 162385736158839078213224, 94707893038830193920988, 926172690446319104060077, 907872079463108905203961, 117098744882723827731992, 161768511125253934815069, 1562537365784735565507948, 312092341202415708083843, 297780153615984694446703, 41926231997383347339294, 884580507667346182486593, 889641004336596221808694, 881542613537936578786518, 1568073640519929698735602, 45184585864718368301724, 1529670545852867307915614, 613960703003032099755048, 589110723142264496124331, 236592580235648022746788, 792880602332004757035215, 765433594493168854873741, 228067049829741268897423, 239086594844431181799218, 598202625932075301089898, 761691751852718048013666, 201594783491532103011213, 301761912944405694303523, 505487129684121573847875, 503158282359653070325554, 497348116466939948215832, 254815561686477819323905, 660514170337625310127716, 268136439921474702550876, 666015605801591479789957, 572659380133889663944266, 279505951309582080433821, 497820219564028688340981, 114313619199659075549858, 128074799721644943029829, 578192827010498424470594, 114173917089654960878832, 938442994688085557175569, 991963862733335932264805, 200055089822261121149745, 1014426124759832329747659, 115180696402323230933858, 867740155891925553476996, 117662846448293676855053, 94863397154460208693638, 721316520058236080037452, 790769321701209749886940, 772660924262805211769081, 93097681513851108228990, 77973891279622736144160, 86108490992378602260934, 789684152536950366285991, 726923789988547808312700, 767216018334996650403188, 193363673130847340436590, 174827631855927094524950, 1030852481565596072938017, 998222064801693168900842, 107942205275315375439869, 32325655076282602068084, 62921220052329457991489, 36704523849959260829074, 92575670956320278084527, 1045479956959843552606739, 46198142782397127930997, 849032191405157467161511, 762623121484167797341482, 50446466792243047386988, 37356285729317344552253, 45071870588203035153571, 65751764436596029441413, 754814815127859858847371, 630072923747295443638238, 1504527849776460290739778, 1530123589898002615177237, 1493506208434059611364442, 455377233503219563676316, 361460660921482857596905, 314945972465070715463012, 495295356992588835432753, 109198204957223344073645, 465985535809820593287478, 427646950935762982565948, 494970174772911475403963, 401888054559577106579172, 77811591696820179165032, 556410609937659981726511, 70278799297331314777424, 1067208636210786109090368, 315444301707466820305663, 579400675215932844411369, 1085013851525169111026154, 304098617489036074447884, 193020624589554698282094, 203716810082502688395041, 215673056301893761268328, 284703307675499486131899, 280172290157763594767849, 1139600199211099515346368, 1114601798537627924903073, 910710134519129860208708, 88758008430076626325589, 394113544698592080429831, 446917871600548712794221, 190311660522826190965219, 116740511761235946167180, 365546581970588320928040, 204649122078895189582125, 1034673534541569134968843, 216884989857763929093310, 133202633129216583689732, 147060370669797624099356, 216783350406081796105280, 932157469304381285368536, 976385573670649901038029, 1169046625296857616386029, 84826423137969001217162, 1220041424072042970109427, 77737166297751882970035, 101267122992993351359708, 1018175789525088127918623, 1056786715879004339191784, 1110333650974528511029991, 1371195990589869428159903, 170868846981512314662441, 1072486422816481021792983, 802627586685058272439184, 789444884393108934690967, 836688941262929232156834, 99729556893565374876682, 105708337292938515100212, 990384666698784492357469, 145623756915366568504934, 119127587133938679041881, 792670144804183144879745, 1468959771066674839603255, 388232036666880398075707, 50453171631986332878551, 35098022843039591749602, 425227792138449595015609, 1433462470783587535269939, 1522782596424243247254576, 54677492862988894170358, 60065377940589739794890, 54921744329956002649235, 27914884544643586391364, 23060833115794147258194, 1293216904915781261097067, 1222487386860149576282887, 51906674712266223467226, 1227511584453421475232222, 120651063225862382536899, 45012923841214199342018, 33069143611101646065494, 56395919490854826461846, 1136661208077112580241520, 1208609184013382880746711, 1194631614398487442931929, 37619924404791858764601, 34251358093364760907701, 1260817916061320351721387, 1223274432585497514041380, 1020354992891803671610866, 982616917967980982568842, 25352410283231433633484, 21520099545464250228557, 31358753284918111073869, 1250729027006095540585319, 1575211251475999956389537, 1297977695858958095289835, 2253356279800805605988, 1344691552865905829385768, 10760205064224875333328, 8904253156292465441170, 736704657017018414769, 1387782642437351790263033, 1387490016029275198190145, 21453625096689826712715, 27680013274667454637244, 25214544614698565676922, 1661949463373051793383999, 7438205954448646097793, 1126810431258364157227126, 40971053147712730214376, 1565883828440177652579840, 1570369629816399942636835, 7400628418527268015639, 1132311668168950260259725, 1198411972375080972565652, 8971628228343788456185, 1304765573098192148308541, 53057581699527486758033, 1095325190229779885067532, 1080296714541781532116603, 1062075763058707477780805, 302909646619478427288439, 283722312643043284622067, 1673291815104401027620079, 1572071882214189375309873, 3335445568293258133610, 964137315430346611526093, 1068995183040774157687772, 122055391938417933613, 116308768553835540252, 186591686370074493928871, 215678796747854308266798, 738580834551910483302, 1577398289589603304396715, 1577007557287801487816194, 117605976459214206945, 188054526526236955416112, 1584609921645386207952907, 1577226017878319228588729, 178854537285216631407500, 185612008391627605505278, 594050199756135990069112, 4107165379591707452657, 6068266955022846143468, 2082779450784580021992, 577902615365883405033632, 1591208488004642600191974, 1279402795663285628634958, 251088421387513001223100, 303710370711531877248023, 819699725132233753755942, 8417937851042688422792, 650001999383331286697332, 293622599188323349813569, 63286262651756138736869, 58729358635200861141620, 1070306646559190485798221, 893856047970737200340594, 324599471317139772065593, 29230167023621424685357, 50629560334242780109731, 9937682069795417926094, 246832664192938868625015, 237630224843893603763435, 219646992001634498517372, 1555105317054504734, 238287624934706155947293, 230915268558683642672672, 1167396923966639949305998, 1363029223832077634407, 776099710274090604086750, 833080477316661572697217, 806826671660419932745903, 431777507164943077293696, 330132465918294417654124, 303183916411554184310790, 295246088068578452806113, 1571419418865757831931304, 220683504227393320911848, 1570579731740156100630514, 29678384379596304281581, 956288765717829112607754, 933638019961071363490534, 26979683704538486009207, 94590987444430334999568, 1035920670460456644989035, 89001822197905220786576, 129912514944922232244674, 1180447523564208234671184, 109739541609135951207683, 1186149747210237380168558, 134618362470598550703825, 79900587834994367865916, 116406273272608333493542, 93619842593067739262371, 855010575826142797328836, 58941051894968545314672, 802313326562699381798951, 782304950315714388943248, 77223215946771984337214, 103861298602851119273484, 104603871414737646563866, 166481330497748665164578, 860903656261521275965635, 599213216119856737069274, 549763404307742642496697, 95276862926749811277691, 782412975967820974719553, 172732925682517719667172, 119210058183500592671084, 60889883075708617633739, 68987282945148457215845, 1057027029820297738977281, 56762315731631823160213, 961059285618664207997238, 1064346364471761389423763, 17198063931982912942902, 1094712785776939715147840, 1090613141002649747840252, 1077880041722943788164956, 32690720972957121244913, 33394146908023560942942, 1014220063413654264446035, 941435462896152588897647, 928771304810210786327054, 1113209717861640837679746, 30905059225705925491513, 1286860286976282443120690, 4843518688954246141268, 35186884366236260184928, 1025820867596259049282690, 25500037686459198205050, 35975573876471621102453, 159213454854363492246736, 44072180891297495876990, 59417188108496630263643, 733338518871987686913270, 757288589476665197865545, 1068188007024011686600573, 91439324711504980382551, 1081640781523578611796560, 1175197947674675733750103, 1301574303564766679886028, 8018594992934762536603, 1116512374695140532421482, 71478470246544625488745, 89424125885569845833457, 80995008401973547946290, 793860628521322049237813, 88094806947198359944314, 79798401911813712228788, 1086027629957652285344359, 9794114051589828167117, 17682763072669856234762, 879421850838614481557693, 69124567291452354401903, 66937529288316235513441, 854269229112932755672433, 85525000833450087975661, 15179499140437191527424, 1266601690729267825813918, 71073923220587938988632, 614565951266246354435096, 609274924353027791194042, 777410924935101248784154, 75673633949258569166769, 60735266006841171636060, 1156702925077653313204482, 888115239620968615820174, 53676752112858336692456, 1317707242265460513813670, 43649648911243680450342, 33083213511254829438895, 613588652652686443819690, 692747017590893640162328, 25121843556553617631999, 35309432470022452721002, 1097966456625266600557313, 1081242933925053488906158, 82728576539250713942214, 71171366948092147200219, 66304845564899668251297, 55637601555309022905202, 1256057953725793846413676, 57248919802976937574933, 822883229487154095337807, 82755559866888848267610, 1097545423937459806073082, 1087793707617594753939213, 1097503504414353922129757, 47901479229558787768867, 137392546163319589678200, 1203966762745729225037320, 70874901283337801899110, 131696232484472211329334, 965618549725687099445841, 863844254188216788420389, 619005420056681363457704, 596647173782207692384514, 257165921666650226557216, 631643943664513922211925, 1053713636434770672152401, 663161953111172590971051, 677506530284795729293190, 710302445123955763193767, 1057491886274236142279951, 71746818404336673235317, 91445437139853650946990, 1191779499740097541668930, 1010368729216519698948371, 1053472676143200341111869, 734353612405813304622761, 1094373899532861836620159, 90818191010120303471128, 83768688575001423953597, 85605400682868163598152, 1235568791673856283010158, 652230978027928804218995, 79142680465322111397229, 72583944259853802021381, 662903428191791375085373, 81447767323885834230248, 227566468376901738291286, 270687204721082628319094, 175895764761400323377746, 277235749403647526959041, 59894404071445905738484, 1112232761012673887723068, 1074253671178888961902892, 700834491151948799734306, 676146064539010493959694, 52044905959928969015573, 1110141649671414574438869, 858790806952731328879246, 283471283094177754507059, 253351208928086118583455, 1151745290547990009685451, 33940129688375793352528, 825065960305813188254391, 1215742215872675379207880, 1196778368489908048816728, 12901564276888096908841, 990802024401613565476330, 152147495341623296416238, 1042957905449156683444004, 547477359414081699851782, 547342071113969201139868, 378353337216366891227675, 365316605093452978334755, 696222337031339891484867, 1263494297523603840362361, 1224284049617169213743414, 1232018873854122458382099, 32922424206032090685698, 1014794069105543836536295, 356848846167661580006661, 976364511139782227903931, 987114315162789675608580, 338809569862491226990724, 334399338933699633155947, 22042087956800481959474, 271136101744746139005154, 261368929096813640993248, 1120187221891693974389674, 267244342917361236328315, 1033623708523709346501719, 1762249681336004695752, 1205350434323582259578972, 254983833373446842583373, 270596462076480822217426, 135189414347667194090, 249198709763514059553404, 1137781177335409099387742, 720293734867390513020956, 1084248131569782078553824, 812963757318188986421, 229712120024577598513637, 289376499097092362041213, 137836955449387003133, 228655593907835894592962, 41056642037491890283580, 40500879928398053347863, 39078462975025104691271, 191001409118867289330014, 1055855547998378333881935, 1026501662101140260004595, 1140685913889248299189528, 42461801367713819423761, 45817865785677545651723, 31146184077479440065028, 226475706511969638411906, 1105393419643648730988829, 278936985102597316260269, 1033194947932010902872948, 1071617858509157261263950, 1195315423636705129809597, 224583889968395351354411, 230519724276612169803629, 7001017351540568779508, 1280161543183922354463411, 235240289432578573488284, 688952176249093167181616, 236687079636179697532625, 1426861473003725545057776, 66608444903849007958331, 33922111855811813665629, 1240822186523064188681129, 1331294818927182513387951, 1127021916040813031038472, 1128235527995205052745211, 201669556821397330153538, 12317517199471673373871, 392147699160249615016283, 1611109298012729586422, 442442944679792054254271, 781564108444097702929662, 397318588467901494355879, 11668835281688866385113, 12609979764648235763054, 1326842830529625405095142, 437834735809212402905231, 382597563797665946642355, 1160638404907674371526864, 928786737260158217242600, 888972682929695720584748, 343178967435022249160715, 249291471038410953417938, 250398294582734697777485, 303223211801515142121560, 419662392151218215455955, 1151444685355854946703690, 507121701646774424312432, 357619395078639374601782, 66770902372147055218746, 503496844816703395291335, 251075864803856742838350, 459184973962960272477542, 233589017767043728643688, 238583635689586612116869, 114306540491102211127773, 100176190554193349700609, 463792300258506949591528, 985513862267703581939107, 936158337585159638754254, 375273198633747974826443, 68510391435122754880730, 669230156933821372908942, 658384095522967299423806, 315691297377031523365601, 186250728269764315563996, 69458632249726654618329, 60041336261667244137024, 137782706483205526019832, 92301736781075832428469, 158394146662395527826768, 124589173291915258785909, 139562470801111313656772, 285892183311820812561226, 300518956134527872859748, 1121545755244556076321168, 1096363031316845478800644, 349861535227879586073611, 329801295702049378118437, 705002573037435242315096, 1231190121820675104776934, 1214284383429271628187149, 95035670273668913378934, 177397533532313933100746, 1249219724696543213357016, 1143098668267917294860130, 1124608707650984127382441, 224525473084986840627037, 180576407870751905085522, 2070624396732597819871, 1154410666161153107826386, 266701521871590227630504, 31030004531469679717586, 249484387254497850338723, 251265128558979525998225, 174104968107899036014752, 1072366771085044271228513, 743634413190173170298746, 1057954387593471015422909, 252125532211973596267239, 812453865114842427379906, 14659689468324418147239, 4023628214317402463752, 747341687374453540763564, 178475426742208567533010, 179203658846194552780890, 1177942333262527531128192, 186621934700127581258143, 1133111359022285306281, 185417185743206423621638, 1138872940192289734527236, 2276124989412526761266, 218343366785759719821851, 366713225801860618594160, 1093791295358175885046598, 1092064903493270661755830, 251337165559788126246092, 249531041816453957355091, 447634754611550063993724, 244058898116877275262020, 544010002496893499754679, 212127368992533742041973, 1260997789653630101625454, 208669667227384932311058, 212554039850031145964931, 551019062633411729426071, 270791580481409287843964, 269374928021234189958331, 67844480486473602238979, 336948076029562473957881, 254318547952219566363214, 234158905640134711768331, 243459022998709093803195, 47158692378285078109227, 1109817769495432671830563, 1116545264639664374821664, 228937089986532198986778, 231422914814240770510417, 275812015894334633646872, 1046685805516645468865265, 1033949751879093345052624, 1045205544398378184002987, 502887220242614719867777, 692172574307167123598405, 238892297000593884543610, 214305813696967285918179, 213819046872921064415857, 197589298710417395449523, 1115491638607325882931603, 202936152438674335979299, 389078934493145498759627, 351805396940627267833700, 60341240324565716308312, 40803616464752953775440, 23030945789544585089479, 282090413926965047197725, 30451022663086281859409, 505474754402615042348227, 23451582222096155254184, 288152527350135746846760, 286417346040696613587462, 249226530650738232705926, 324602674933543843774937, 1234831749715898373012521, 393631893299209914345045, 270756647628407832284976, 1101660345214377766814326, 297033355547702115449108, 1166424828403360063600841, 563600530337846065113007, 1154502128431366719181, 1149226841639823284739361, 239012867032880618385022, 238435685598460124609997, 240640769461870242236439, 139742169173261736335459, 188956416767133269384447, 198566557591829865549266, 336365951315780396033739, 145635921877620937037004, 31060763281076678880390, 257181122111782779712467, 1123843563652002398375662, 190983617269958348901730, 272273712802477315982410, 1166036762150157359658014, 61899864102975494696626, 10340692363813331561728, 169910467088137780914148, 1129363212077571587771264, 1139081799964407956035268, 96138984454904365449226, 31013871877230346396189, 306807099463024759636646, 1075074282321015828010973, 32209091147585290511336, 27508558108325820560910, 1123060063794779969181771, 172147309057063294801085, 262539743408390429419405, 1070907623775895821728675, 64837634160102866285098, 22651426024937932982315, 240287479847434386564443]

private def directSupportCoeff (j : Fin 771) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 771) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 771) : Prop :=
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

private theorem supportThrough771 : ∀ j : Fin 3,directSupportValid (supportIndex 768 (by decide) j) := by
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
  by_cases h771 : j.val<771
  · let offset : Fin 3 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough771 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269196825751778493621387056099554630906719196697805635574870517643361047806073653221088581844570902584906670474883004617923536639822960534788272147935661979095541019367483849624752364830041145409362554939983017873651387535234011588412224334364928 (-1882676797833040893/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269196825751778493621387056099554630906719196697805635574870517643361047806073653221088581844570902584906670474883004617923536639822960534788272147935661978986355454136272769803940972304102689334764369898851868665687991461439853126821456119759104 (-37653536080921071/10000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3256154632318898958946392343656481720891861979433714502546961822971640848062008554183349478828139753743528167746066029399012203455642297877304977614746133736559281243533239907074044710653687681071704749201436862429846521861742175636801042945835264 (-937583002396419981/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3256154632318898958946392343656481720891861979433714502546961822971640848062008554183349478828139753743528167746066029399012203455642297877304977614746133737296882322039556293759414590738826495610822197134506350700258257641796627536694400908165376 (-1875166001662573173/500000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3223686142572284655603939681238275107999103039521977084883666349079480169254663762815126587426994041029464573438511298208553960736831348571384633959329021056461293018492771291466238588005753567695761198805981249943235738842372027730392218215547136 (-1856467964106736791/500000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3253250581798722818907379466162170764407617650030495471924657193600086297152056206947618147184420822413210965841143201982773097833672149059061829462754897400259485673562382329019209166849373072058006978486314291610614327121849881678841309531992192 (-1873493691026722401/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3253250581798722818907379466162170764407617650030495471924657193600086297152056206947618147184420822413210965841143201982773097833672149059061829462754897400982303990367655952851587333326018885914176765302054269009221296398058471869348003168383104 (-1873493697429985269/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268886815174512142390430457631576806008179376346437275164349854085023278420718264621803799036549295833469320580259056203455151245292327413256482226741377348001275789631700569020023002442734170808815014840221522218516516524832414245692303392801026 (-941249143949997183/250000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3265947861766289387096217825852340175573365431162611122859325864939215654449107200215827537679113610052971800111603312323438503646481600729023232095057093898157766468192275766917041058777606383760880462484832367275077336318523825689052450607321216 (-1880805813713229849/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3260360534516300544453080930759213116080791330019409320381993575860510210958886957515694145253393274216912517615911187540333079576382509208239490192893400519145361268874282030946631109828693678639568998100950584892735961495087897858828814151118978 (-1877588099706817629/500000000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3233721400106043815434686458050043149364373724848451692802174449033793825779303360247856757226406960591582931839051581556096371372417892345720839181033075227372461838092060394239309622037914558372015586705821779814223528329757184232972040344523014 (-1862247086028919088511/500000000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree2 packedTree7

private theorem packedTree8OK : packedTree8.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3269223575950304064015989628052824165833397581689250715174245537604454255428493975840433505203989411901960033320144058024275013049876395856370338650131150181708482026927967977186198254409641331183437276219589818041166027374973460078152008475771144 (-1882692223139169339/500000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3205718813025851088702522811741510835211742434257899458860951674798160216794537112218795741039344456350007300500745767272153992176528733815613503899891377248788483102347866056903890603958939719233253208207931378916352291821948140455403367714754690 (-923060416435776903/250000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3235654785681470726589762224919572634565829345516297917017848773629266897705409508054478213809855872082067919653186437311881070107225081664157671610617234195857740843166118155881941719115823941123969071847346369016277318120194682296446657142620416 (-1863360527749089609/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3259823681213659544363933280140583496335198000986613153177713277106772866656994817016567712368177979435439247051206805173414036527051450737593692731940746110620729747966975924154685192307049846313964126341556873207242243234722880585625947877572871 (-1877278946919684831/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3240633578473665286011043310810352719512067868753981688936059405277403517880514146457243360298301101722687649823859133421802411371661988270101333622458572301158260934727309532158703431678560155965022977610782632921360979083576826189923806550589704 (-1866227667005894661/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3198332424225553900887692118287826544065296158295350749800569316629998913612531579983380766355348934968059158956062553628378166018347065403275797913415381726042574507031367387669604042329803377816894733909775424245723283383439028387197653980496002 (-2946987449494287/800000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269683017772888384959285035206567688656209949575345800875685937160771816833840909139265893706418173090623322782812729464178051940334989639913351764076466984172412826680102018100581100826784212724074652604005514074966128124536940041758864509403400 (-941478408710440029/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3237881407610356555948679229451857588156390842635013459471436649029651150994628372179400088666945300895077341841318314137458674084302078932844462697014950222141708724806810959109198607397023497543383638924265657800627513237924390785908875309515016 (-466160691892142259/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218958546386304480416011392076172277073274437953717354162715762620009302609462242617519349275346138717109471688966979219519046459727902057606958539014816385740887307528134894521912817603551429102825572205931149274407398873237414624180053322915970 (-1853745420355829721/500000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3214326802907796824220303710702316025400764460313420301942398562121166431363169319834461065141741112635090426407329177419787650649945514569881885114045243247169094634663465444342908820045895333042524146476720537889536460130203429264624070892093569 (-115692378340603389/31250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3243098998669428108954385802877378471733004788061587947465921084900727160077747904168047507499496289773805830221496902373593336728980919061485847499246567844362911401816252833685622174355157078795283808362650655507929547292154274022934828373934343 (-1867647465033595587/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2759634534072680365614351465392335081647607515938429614389320440564262333478374640782219399933630486725235392059064469416061543349462063159479013404907208748369262099383436401272355962636475636235828724688343448045557255840392194453214256868184327 (-1882384991990341915611/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2519172832016549518406659012812851325131517203287111274314134595990160812552636615259700685583172073535322465175886578241836283993281664607536212250667394488085455886885194967439966621928649223918385297583522412048297883906978516146362200476819586 (-58805963188846824819/15625000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 771 41 4 :=
  .split 2 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3190956949089503838904521953531788518838209863722044109117604307973448312463569183027106996989645620150027707416373818707090931135147136535580709032854120925064101154709468759937688528625580704486448531369760674413814679833749905354177463172628752 (-22970247045135087/6250000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211899411231846047818752721274803231179419232892357966609503932578121072578078737123806621825039202814666829494013493584367702642826877381002554065042688352998832617345131205352508556095399315865448327724787237525262192893996472003512049109729544 (-1849680169501199019/500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3154924978661005908786308670649392258648870987286926716978449978952954665421421096396727206725259287163628428272265704199375176520311724491379797056231804759008798079950682407019299869343315738948032068569070788123548827351431613529214412291391617 (-1816869519653625843/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3016919454214447236797974027524753455574225986968527815813837721476939980522702511660367340421088940530694771268107536305209326718671735949761984730911611346397746124883855551843980843538825099816511420611556816430343949855017488673327430806065415 (-1882809818903048130087/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2543825106501259299638970770767726235930975255900239626776603641916701914590823067636027151238754745559683824633095717712908220168180165780494820845627116670140332571780370505920832243228188238356108682181999769151015532356949621763275067106254978 (-468144593689899260757/125000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 771 41 4 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree18 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3269516395552860585011080648406145331690019518448832615231482054819627573105003615297192593895833833020558212707805843194186483891512081047568693735985175519924183180084826455428083596698585924483781459723099995592681539000420922939842908557295745 (-58839401691220881/15625000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3265668169817147441546402519349545291037662002757513002879737453610226660429003616065170527174598305505763227797818417549906589676986576753207655862666091270597855267269762424224888400254874697584037127578513725739248530567766094135763266489282688 (-1880644679619280197/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3235834874165021160681504646425658321107275961189285446731875191625139418037787494254954515532439966475389278085171254397235397458276411640066795412879235260975005169669831326922753985401485294953926464157406678989465767705777956502880961817379086 (-1863464256344992719/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3189834534722544516827717995707920101617572665060719810185710996175469278476299172000404831347596866397142929391185703702366012442601649396595182194776281383877979256094738665067209088236626452450952241595718663598461548884402372863365198548730127 (-1836973374908272383/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231947786407691849159009822247575925792190332781671458853053195202491446909175657657270573982043178256870539730923798346644330891391296871130370953952809623532906434378237836817571750456651753604158415017923080545779108262704832155834779042742546 (-1861225693649864943/500000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3267191316223364796165248971617165212906327657000374198258706308687999587443650939186223693283804525131225096154443489500982835560038768169857405366985863590727939374417940914608900186279571237181941833400255249110072666453646872998712774590628116 (-7349694673267647/1953125000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3246584130181725578557692906920893822017014964025587705775791629606945540694324235110031379969303856177496590801420461287534852690110414572209771539326287816147219859037565837981921219984868915425672861787351287298855053985150259596375338901176596 (-5842670449073449611/1562500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3110285070444425506601047890586974010537072041055407304101974437687874722180075679631111395842699599963528116246699475303988946931109495079519257228125835110580323527947850451898007514641182843346148144604145698389746027162479889623727831481016449 (-23046618534067006569/6250000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3247792499422234341405589142615511811703980794834429703307120712026816116799460739855906694758929149104683902337511262861330718188801048904510442945292801448426432995628448382335592908605561253209563812003516401091633217078821676488019973744001294 (-37407007441972515267/10000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1739069242846079097902990652828829368876374603700917907515349296406092365980940502991478679238691746165675036614565211547066635244030163439157946793311539985020714644076344492487123088740007152256152663661372773624944613588884059069181949737074965 (-469793477286439009131/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1577228874762260114852197085096997131368224958508809147408990945772948996698228637564002561516873045946126914713642980925862056406020096034048236213899255319975843746707333227342030373265333754091210395036579362246406819861529407157810250512888087 (-374970167075828286837/100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2670779256574055272015111345896720741966656077464071733187421224141599217333058007953074687577839075436045626221188035395332786995191768488147938261947337534800076676184250501828217250240741084937699548875322815950082480644012668878515156331151489 (-234757422206955741/62500000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3056250685252926287886983749063386827851601178206273926340611474728011742694381243502574014477208057114837167450819774753020648945239213845609305086209024890146029243961784848630406801499118896334173154801847211351245879500917001404988279390437505 (-1859314129494717011781/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2586052000948010426581909584644819203409387762778224093968233329279567597039391317550148908947986821829940257312885848760078483124655217361411296734521608722191531295507188450518641869247721836829669658522715174941864774076196028913654100888424730 (-1880197251183670530651/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2922900033959939102517156267279131365206336840224600510455545984318754029309186004456740812083862767609502584038296483555095243078374505033730851524162826872418754467206384403247885996565275054241352255052104714377942922073861450602390195226882332 (-469953324187345569141/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1770306363911777603939631068694245033858243185821897638107980546843476105237886000292006930782267045927701200734790855942420499467324554887628235194306600224946876056556389162328330222526418625940760660944147541276091471520680238547349752940339485 (-93530119973684996061/25000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 3117078891555862999210282102521493695702337856867109026892902319458417764296409291533275806275554994651152756567975557218825270101645361470044979969664759010375363345625110523941692363449090619747385150539593319913918107142262136210155259979931922 (-5884256702270035593/1562500000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree25 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3189775356094453109107278882348544246025950207605065533650161126979625135454525083392617926308584726473035965748317566000638602062838614861595262037101225380955168360895222214242153480364690015552250568037928723120804743163144821607713188587213068 (-18369392782877487/5000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2852585274779662414944809136180979001334054364613317162712580407054870229115020790224037385809234435923497429958917706408086565750498211742544183192492555906369758817360687488076445117297292340906543293358237569408231129687527098796688034806169869 (-930805925547903424053/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2376171792647851055185110654892063234100798015829186948231814463343467699104662746825194816959114070085843918364239969070718846970860790515608113522585567680241300182068915145033606936356766364735733762932110903901803732181129859700472630144839958 (-468333264691852709913/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3252202036529152838249037748358435178791740356327501581736709715009319413137826962569805932417006659726864138990655283906689423832255701452504050853012656901912790799781672920435870553801361013425709827820781783104472076765952943207757379110392079 (-1872889773717529141701/500000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 2529584597943383290643527507653390252087957071508190654187759610189427692283850393890750411577565888010064095851976324013008427527486472980387987660715563558467403351989944312774912134108279955862946790924118394252650041763081667883159053525426450 (-117224855254876672659/31250000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3250526203011195276207812877141339768313350625226378412362609860234393339625645217240995561613997650976258030407362355343809912854949149613888530052292339686102356327683114689638890470919931885298882122479132460462090830008697702609810692212748419 (-187192467610312487223/50000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3238211786887960666984548510835867395767358156580902366056578924772724737180692342781930361326407006385363509995692794467678853318036374581750768364719515892134489585690151688672653755790371098584169590540514507042728762114901276214363794645614879 (-1864833032222473359/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268546147359013584099002980794228106950376436954515807785425581622688715066891035027757694635400173694755756928507759250356101463249510807394621712838587558909382940543601567087455563346985331911748901104079957859162734124233355716196982898602271 (-941151055982855522169/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2997393215825013469189621401824455439228889254308282631857741549788945733556604380540034966526848896467463742251274186469697696658919648772574767999873836148654553895946413586495163509698468637711723751644550984419461955324658667850607585864352015 (-940743929000059923/250000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3121277761081792760677490146902450823407299142108320088206616705420412102377197923564243949279070981044836109404392501025352105373212336204257207137310951097143637066054541640384552036058918950355745550887563576550443978880025139460021651619262595 (-934058146192697090229/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2211185658520663732141392948172506288793302092216949914321098176090626550609422995168029706002602499504251788053259634244772049453066591136305385329768470346308506556685596066075515079370405995611939349259365474622721606860700200602133676516122901 (-941027192754953589561/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2049028820220596615319181798809743908794803475981525875433107436468351659689044301832328090460115514981030917725522121304974765846350144406678218858336644771102307389282648967918497213352868512750638947428153787148219261592059587391101125596995872 (-235189289555292322737/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1201597924664299434777935920970156242698418261666320130670602963153079754389016461727239381708366233518306589687493801365027625914298492284662255915517056363058930512845913785653719108757921964264224674422455728193736939243824904292396592786743573 (-235112125051791457107/62500000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2684723090583530415622945464442214586034185235772461880403885767839865163674406152238496325469444560113363908062087663874066994685620364942612320768063963148635619743447831344202001724497058552744897672576288969615319802464595429711346060318810401 (-75274365012953096433/20000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2478090908579331151946019324797771467896943663450704609527383130695392905999432079272744961752371948079838643426385385907777621553762965535366660708106827256345467063130411566275230738986278762869486841971353012969091018858814895205912236372324641 (-93782394860730072837/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1983986897640844769716317291258981231996183828494127631142553046399957300337593194322453143561255572671229068752036773447982269203900028696868260789243698990194204090869963974004779721421628304424611455123389862974415168679273529638510186392596770 (-188052671582779861917/50000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 771 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1988457332473325855390410370785961585005336651113227563750833794616276545041448528712074566969316026303490591996034096298168652891179216996490605169632383021170683341542007628195302595139712342864679574423487224442614879617936513444807978097324312 (-1879214618985815501937/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 914447488816290970079265731908025218234586916750139168875146838409556152468694408056573730985310914103099913932952323843906939017990413717155517273588243563248778588722010556438034330271983234679461811326257683224973139365113672149615318626050327 (-1875614190743588191047/500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2188911416776942572672915643663991378814500313723279203594229255662885280758303305456176279588862731901959217999964280921493670733388800818610925826695427440777326062630021876100645171833100584042472982272261130173654886251204131267682932008689943 (-58433151100311156519/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1178526829148917382244131278784795962185150120368917011379044418450139747720385518418296846211386221254059039158467300683857310729624226113488718376637808442042698891871279274940043891949365649865812025696676240436962437462225759037077455645032727 (-1867888108930198253103/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2149642750467634482719187629058563921308130910676071060689782441628754260189458064432623848037230145949483783349171484036029214703037513107891395815050044098333534308463814278082282896427874245271019801504546103445970543155378226084253255585489175 (-469357329138837862509/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1135311583891011447150987554765286253108486335823763038420615050528717974250076846355415130317991475056990563631394454883998649555241054921678160756593330265831195299737466406115161587821769693979557539499753419192192790671714776665932736830935319 (-1873940298392517238821/500000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree40 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree39 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2689741839368459314767461272880268285496077133705216950477053992249868515062203286166504340936972212644937112046796599856004003661462072720116447547619326122500174182936595160609291336104483996301256013168831241779857719551615202125922240347144480 (-464851604808379299/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2271048331124333026169452020030040037120998132442560825590575671830768770098390384273243916928075132700167669732982972326969023076138139007054537205051514327481073490732020577501728649949324360113520947869086392017783554222617607460934643572461697 (-940225298303607087/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1860644076462875327010729395871752150678626001215311366158069148070467428591106419949351494837878254794513876029167128664619141099485149643011446692493953756689087528790220272787064890212332188376473726614101419488520162731070977725089466952876318 (-1833565961876759229/500000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 771 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2583914980463066355090984230647629953929330098269637059672675083414300545241352638395898074967399584698024650911028099476217006329646437129823098561856609926156386444999431175709460309116411817201155691301082981390111804818897719404024157039395105 (-1865693758615992771/500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2051494136228634561911372933291900966193844919266612926965291110742952491802879512421382885378668791275820704329374656289755696410186210952611104252297963046045265475672107499865794765966295492157657556490383450889632927954722756962336648479015192 (-93695865343299331083/25000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2325748475881864626223041361351698418355522631758977992818094409999715540763754082340185769557841343416014441562821162003990903132569342794994596373302106290929342277505543115219744411350364513609381265597085522958880922209194100249352911969087768 (-234014763446809385451/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1395630138036562238094213363016928085148388588784921972749812234046547524964032062064459862337580407809326843656961794017556782804992427653129495017626970481753482001848274135307034859263305016355046999732246989707323764778801423348565560030376216 (-934151166437808740301/250000000000000000000:ℚ) true))))

private theorem packedTree47OK : packedTree47.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 1657433315176821393030377353198020525912458497431417752139571950023275086383771771527078034838163954349619012829450371493287953199344367338555666267807501136858796762147859811208348633713859376834767163132131113990994289146373296850662822097355019 (-366806245955364669/100000000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree46 packedTree49

private theorem packedTree50OK : packedTree50.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree45 packedTree50

private theorem packedTree51OK : packedTree51.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree38 packedTree51

private theorem packedTree52OK : packedTree52.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251106606783100680242484823904728705960801678158061627399598551158888281663490463704268397703096048304059964609350175347579836473119018061723646899560120294158718734038911184214677708903149462330844701108379081541359853244372727022038692210897177 (-936129471586743945447/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2947390869563965999005019678615435937794406933689128400667621521184243895512049030807181958208559110152284839746463445363942134190950805907643851420927579667706003846881597425191501473877775619122994192096483532633329770249992611178852959915565338 (-468881691342293979021/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1636525677781732860403897646471501416798672814651051071239005876242740136236040213107303028334697344997623723361237059498953313397353010697297318499854862936126833589960358303856439121114146293827709913869502559792412783645460880418860536552526109 (-935159532285580317201/250000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 771 41 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3260918043035524879129970704731980674250693593351173974889806940057597077893712455121206052072187635205294429787755482486662300182638922879928700483980295229388333067841831449284213844090879648943696333995399520180420817549906476392379168307884324 (-938954600414756574453/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3252929318947101427793335923700682354533019919348305733567623056493994516140637942644639478294136470491091182259800998719085250279579199066295490363815959138126356961181820027612906678451570481066486198067007889592034206609685352996091927715975461 (-936654302337231572331/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1992661958371090418223361312608045099623465331918424220347220801676814320052132863568722901442449049419236742934383582001985676304117160122649360166281901379315361341521381106363255526773425442238736457809636464069250921117741186811783694107431205 (-1881840188948714294793/500000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 771 41 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2617742573042075750988993533730709932357145497284057043273871669920005164765747192711560482405817212996215142694884614526124009355390565234696182512673554540904941786603194935537465470172187903967267791199094145322562038393385759303732901315473689 (-37482139507344887391/10000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1665179906991150959864691965044254957675453225455762688675621212789344126825653131638986298739417966620931372322656651647586485556179696846226480482090464451447396347925119326002053149343034982469469670805531929318734399823326640126577778148974873 (-117333903194703387453/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1809441539697771508402844760593349083809428826581766456926883534745543758258943726240904608563267734562091213277192734922457224949135894649980168566943277431694607448213763178964789874979535194751029150917817493671630508338764867514438053672268058 (-2933865406993411227/781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1129543126280217388577610512060158137673132218869844652581686243615919457194152724688086045578428448919537412773757686582926031440983290309606873637886840199092791653465924659024933034584856949013005901670738858790762255167313137230504828358635802 (-46759344174940764543/12500000000000000000:ℚ) true)))

private theorem packedTree56OK : packedTree56.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 771 41 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2713627734991221190597550953807699995770941519822762606508465175985980738526121090298592162826848102066000439119028313103956065665498791566159175386742816696569983999408368316664550546837293553480825101480342318693363337653619614982210960683241753 (-933238779077212617417/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1588320543738865307983713901236510532944591875840992101882731537688651238190800688172052018570745701617077828059777343826742953150537538154269128053626557857151649536787982199996801706787030719875306328368703518927574950560162323633910652763750681 (-37469705633177329191/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1423294818275982860019422627007315415761294179501119308732496321863358215830802826580005154835791773272975751101394938005149771812265490917897081385398632569182675467906391715658137744483004221609387731761430582439907068419560639176418366779085082 (-374893595053873982961/100000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 771 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2574746304336268334055322507324563399547224734286083260871800233476817613638202616193333024704166755994507691086865737360535921373503989705009623809797220097420901042713914295466011737926217525566150346298475080705638677052617488420987483765965081 (-117199456353468555687/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1730281763560004625342134554054388911166125613096389404631595917012611094377879717320058709815866095812219160361127379577904654110814111421072771790414750945723400262413336882279740215526412840235525681037532157203372524508589604095472732201705753 (-939853546540372320891/250000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 771 41 4 :=
  .split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2784394017726943632363885016318085959134173866409412091945455708999662179232180235258646169517455614294322110405718879749940444414553861312024065033322668123816290992646689379262342410195356234924827276935274252465660364404559716629007988088426779 (-3648113603129299311/976562500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1251901347405150811128774586798264066043819708304964193322285916258057436381922407622417809357205229642164033302606838423808139168431106062770693683342835583264752605029855235196971338643530417578144787913858890386180778814336626131268719486030106 (-935102964919859270973/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1820055351671307887290178405737398451097066209323737252700000534485109476486443316561133785320409407643894289835517216569672578100234257351493147307188397785869155750720405724226634785375264466043683225463579529221844842949568362993424722293600538 (-58750552574920429341/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 923593425971995670204651400556382214099051151298219956749817269423727883118430574743331416780264244321936920580736464551226493956073599800039677330543492406915163885616671609355081304452337049589763153256221634183170318755569082189790847676047642 (-1882640318962637977629/500000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree58 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 982512600580344198390724172481418451662134639873771808405930247599231702035020435130078650770041242863519318503423729077506195860072251534279983937967690664146188165190339086332584354921700417066186805432956395500231495862342654697859155174056066 (-234158255310984696357/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1275962955626991922069352714345302730298299322757270143266315038853529745109463909486220907834731958823166848475757827898014597923465186463328662192396976289371518061704969757049487530476873813637230862069015541074062321729419009159721934413418781 (-938679225783942109173/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 827678414239490484288126612748471096799130421317039281686923510481078859926591704503329284279430793621850649191372784114360758613963485394476562379412508336482727688975383922553332345270843784716547343514706824671476737490613185116460640296014109 (-1866891317803272474243/500000000000000000000:ℚ) true)))

private theorem packedTree63OK : packedTree63.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree62 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree55 packedTree64

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 2871344639415451654479476575898143534385429576909911718192530783121737655353817361533844572896339682719108099487292795775055005063901040143146708343150371784869597172332940271284133799245453839044257515404065595863379005592298367898728305465917732 (-1868816601556463313/500000000000000000:ℚ) true)

private theorem packedTree66OK : packedTree66.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2956465490221556291488483495001663654837087286019830367843172833935945121842266452068408609220629956157976477991357893237641312012751158551100445068242480893851095193484510021240715318743597321751482290913225040360443064696015729472410794308063361 (-234351953283351678441/62500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2593102853178290502667497506353427526092888206774180921366752570212850446015671361395955612933057798582643315213929441975055766239770270275095876324775149582210973912169426724888039845516468012865955487585689237854059795353507450470877153526862107 (-937104776187901452447/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387798737413664602293269680113191650117582791615814625589025222569827922563223481847321074601707726337805093293808652163101142772075477861594196239763591367277523599732775712159983958188965950586015732116361904289287006924558699980298795485237543 (-467044423628763943641/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2116989327508233832434418933432588192701800346154193756159136859967903867252687214722449243085385071220184288502364494650318308318568732463277784890716176918638340392387234623199981892994604981972451577287682942898367730543657923018451980471824513 (-1854349624783042077/500000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 2299086315984269232612444816932195495178316221893546637810518886827621478884091321930724532117029628284681927789186511689068778306083677195215689674126506930867805908874340242593402063528747714958178663345786764981005350872107352090171993857032321 (-374102747731088973/100000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1959595665502409607500849581814739161170314625974291866984188865473739368000213807544480769499660794339333564666764956073300839726979061477657738132547938123648037472614168691594081900081831912798118683191992522299398377493300291991484082809635099 (-94074374987387761107/25000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2607223103053992358061250833065963351732141164353391728542687892851003956214573530006723788461461455386687032084558569701608503694274895174046347052113550294155229257316559654259954755719339395820609060215440331912083477203765840135952919467667739 (-187526127108673332603/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1436504337196037338947255236107519414674036932473708366775247001984804950528298397763755603282805847850089848684153015967937531606542618091739187772906967559838935482616602376473021166298528421491907554536093432724416087595713909478748144417538330 (-233817719751467643033/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1186631644410494840153923270484242133943705533295812471946586015090695253682821068042490198586721412081334237182611003101756947620622213263543536463715787295658278994385244884153674411457427631932370833610801441253057240908211533147434881256702247 (-5884316505399682671/1562500000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 1269300931988329405104998675733604436684576754521773368099399779164568401437777024924716202727960832761735629805844938418066383303610239375857543823757982511748199613256643944373656808463074560887493975184493031097915270897613777275597618071912577 (-181841541668676771/50000000000000000:ℚ) true)

private theorem packedTree71OK : packedTree71.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree69 packedTree72

private theorem packedTree73OK : packedTree73.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree68 packedTree73

private theorem packedTree74OK : packedTree74.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree65 packedTree74

private theorem packedTree75OK : packedTree75.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree52 packedTree75

private theorem packedTree76OK : packedTree76.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3237692775733313932520727499977451154758556462487032845137144689272918027768002673459550863168145045505666302288949018276521564054913345652737800296361061121353052560946659891325112953828814451571163250038863108860967907462027031068413884793557123 (-1864534175439687486381/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3158181027411830857834332819985155374526863754135857285538426386889077070076267017155350726314251744152247308139270530633416166016638903973208956017425941530322442951804958160534757154473061178427253506943218519354136607045068968901673911170887967 (-940367154150341738379/250000000000000000000:ℚ) true))

private theorem packedTree77OK : packedTree77.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 771 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2431071639228261303324948962218965105121947182919720563010471099983242601887861344245414052067416088879459671920261645003752789845076117739485122025487961665038267000537785615719962036184519662284942891632105988036501794260255242345879040010842400 (-469756645618508483763/125000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1866581005625825176998603222072058592299804050358989643934661214434139912829869028464867060890950353984846049075008407461551476598117856800040100537071803949365095143970238488012662539202467922717496208869690412147750409318478536554837902950027394 (-939318900162848803629/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1792192636612617369090203733636294038584442831492217306373750414592429075804510583149631733508598350999820523496908810360907199232907242873898423162790243038576866022550917702441320603199309542697288473450865541553225854263149848049749649791750421 (-940733350176654633339/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2008609973515479675806568389393127614811482299008019192729185498976235261369637926992077813238648117883670248110792371035249917339762915623671468621459318772873143610834547606090854835181681109625309332654921575857985958577532746561283037038989578 (-1882105025072563116651/500000000000000000000:ℚ) true))

private theorem packedTree78OK : packedTree78.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree79 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2526646998975591544688779831046445420912639778142919666763667507551201402177348460760314995886746232487661253733056378465095596299733134816013545431474838792944205305167584902845083494905127908544893916314708241547947095117613581524740497307926818 (-117424391545920478833/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1886028478094769907256403574750437983698297295183769152485308847160475843993983284409402407383747641682959777136372543941456498519205244637054201881607105765095813709504326042557899185265874954415663877095787443652235557151501169300684313966747778 (-466920835731473579241/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2446525596178264305918798425188141852141515155705090804579917963296739493777077510827136924809176225320351873776990496067682907530600695741413334814229154297135888150720254702200709958503272821162300157792644601769876044479457188955614023823761698 (-941204417624440293357/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1743919806595097517822288041246128871746933523535759988966385698125787947097526107586043524693592515427250951865261422885332515085230344800510209541217487743913856410058935625097190937494147038441888907866192102419145969650357320106790721113506071 (-940483031158937368371/250000000000000000000:ℚ) true)))

private theorem packedTree79OK : packedTree79.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree78 packedTree79

private theorem packedTree80OK : packedTree80.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree77 packedTree80

private theorem packedTree81OK : packedTree81.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree77OK,packedTree80OK⟩

private def packedTree82 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 2883051979709049591891389196916200574517360074198705100683638465536119090211995964044924943063561243701399394844133003756768795925284421750454489009324163023259254006159683432106520390740109252829129234536957044610850096734972876422820882059268367 (-938198864174706532359/250000000000000000000:ℚ) true)

private theorem packedTree82OK : packedTree82.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 2755920215611183523232340529756107680219348933527311211559261991343914129593725501515524837838128232218658003565287968662476048071357059904434167728966822145621091758074919196271038292305559827351960950832018937767674803201866761316302150248714509 (-469618963563945917499/125000000000000000000:ℚ) true)

private theorem packedTree83OK : packedTree83.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree84 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1891240026265761777245232197204915218465650240658420241152864328332106491261613020493741868085619443456151514207824362869925899670209670296543370184243390001896128040753943891356332325191114910068906255408469343365551152118923964003565076654694677 (-187499840006223274443/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1904333792622771050456647396946356288586057735494564360600827255769648581601347042251533045886395119042125712956988306092315033459492891602099370508183370479802675474680927597245699271025822240435129024143491982374631365203679967454239961543762200 (-470210401652073509319/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1830023668591423641182415933062409013697227001233855938805986380487660468152035683800309643670058926729916814679284857038280076958586976573588310243167870681836465348032970325588271324701878768933918546929650727584600678267228756964629271165182230 (-1868519134834870751169/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 916196357929833946195610783657426639337788233619367127766067793245261023159185964163614824144815656596759731376496855967748564777929804589310177083529879344654736231788221101590105007657399918077067706671532316349779916456719292354272940198363406 (-923838520213568710767/250000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree82 packedTree85

private theorem packedTree86OK : packedTree86.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree82OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree81 packedTree86

private theorem packedTree87OK : packedTree87.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2940935372044202778170733646552738794220144933088832603790086176806851997041946696031386967391253845865831667804926366992346409106847660604135230050114688154375291365164132307695242927816034381072461959203447380356001635651169821499136718617182482 (-9393644951928044583/2500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3134357670471308331126920074905017395311651640216146895777156606292149593042445261992994358852543026883188506396004199047658566651136887329423388659514328876552095431264698524051777460414982479763776907266691821038837968510613685100797735864275228 (-940556162251328103237/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2243996639367973444702829896692672602260528484329090854440882369370624344057644317475039792930984846929431022813243728407927847346720179456705077066429466493517604951139599239688348133104747332083433403983899555850457758253747790202363892842336541 (-934815923327410604007/250000000000000000000:ℚ) true)))

private theorem packedTree88OK : packedTree88.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2167753572559032194513982043006771175199601067684068393790921138417067775581830950599012655239548796298745704257976040409912828398651380276482169198776518674474963959204262586885823168926964117939778655982662324904588044724044026696106355043463449 (-1874797684211181441459/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1818512565878831394290634742266602560888607750046476182775952174897111969071807963489239088945939173185053835969666446481699184862394642718694704958416252950184897386753279098867356269164715283949225764546325341009725632696326425664620915524423962 (-928129590346862804409/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1523085795726118687864636327334711735412261911256078254077983646704911716877476930305558565874549640476775458460796326331096992745900667356687069877169568732068319996326291240371024156271594904186655867049209365776666858961579182223257545900372098 (-461112673947692974827/125000000000000000000:ℚ) true))

private theorem packedTree89OK : packedTree89.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2286595952839573043347891557787005202895926437499736561182832005764212704156046650879753922451569939954282252058742730983185642745193811268160327389321587373626270616374457301666944527499967441458868148258106265464461923368754725009185467773837593 (-188293200117425682231/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1456385491072433637575839609692220931266654918689304340158642763334940336551780193367468138214750214445277295421369690085561573873782828378383804659699560872013181178430035971345015128849213635539244692757960145108930513478432397942359409832460570 (-470121160578912513057/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1223938924693143608824036070709964184673096479526515117860219469040176759930486798961566254870207061411031505272475415947400575699826649443486500408206804698971677265326942641270823986903701605596349384530424758794841224775866342635644644936802589 (-117326017823728520529/31250000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree89 packedTree90

private theorem packedTree91OK : packedTree91.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree88 packedTree91

private theorem packedTree92OK : packedTree92.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 771 41 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2860297901395474093363405575645233035401288085568154299876578235459374714534704661100916336682425585493124052428360452214186258735385857456593908115207455116776373409480454938068205972322899752398163441798554903053219467834999783644729006717653284 (-232359609885568467/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2488810757610509401960314284426899149134487612095368950895462622713944333991913036064050266955445062079061978379038998995841433738373738029095099645926632017459679390972024100983035663105194058266748290068394523719953417835389340859546565780246821 (-941280284265269409789/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1473678673940930906304019138318456167273358362081547331668730449870238411660049683914195788840211955531212956904485887113566033614998784334637820953248601145821708823818709678197984083032575324192213949254492042220241356048553582222538473511747858 (-36605626977702291/10000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 771 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2434543617040213156715000729799897000697147819096826765060341913170859513532042406658125774507958656526559896981594165781602154014960724969492410762132206399997641575661120949010454421132150397345684637759256846568071548403042776762044999013032217 (-469000092777723169221/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1994001473911089192219398990217865690427269333826876906497576332690864563517346842672795040723510830434346349989823989500171638367004352810763295265839805242868979227034731696467359164369769700416507223676686009941303398629859361735587243489415450 (-935456821623787560141/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1211848199616587542188992452132200921428764808136143276056238243016719777538173439890325817213248911794556439417262258272926820676453057131384769804750630566968279640514906229212129558419421952822903102187651727987609344437712848212627648566145306 (-467832756002510126331/125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1565840765659636561746747681980743527998536519951340740726590867760766317570221093391041855448370520442617203670428505183230041890553461136227350358321761150672053171102952078749281640346003010401263819486419213324807942331347055552398318326780189 (-235103757299709872847/62500000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 771 41 4 :=
  .leaf (decodeClippedLeaf 16 1475406236664605736120146676709580006099886739533671847584188196779257181154912025319850793901242967940305289127371218756619996754008557280066875096464569838212907442337624707980813046646092512864262043588694903858949530543018924070360625218224402 (-904162440736599/244140625000000:ℚ) true)

private theorem packedTree95OK : packedTree95.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 771 41 4 :=
  .split 1 false packedTree93 packedTree96

private theorem packedTree97OK : packedTree97.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 771 41 4 :=
  .split 2 true packedTree92 packedTree97

private theorem packedTree98OK : packedTree98.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 771 41 4 :=
  .split 0 true packedTree87 packedTree98

private theorem packedTree99OK : packedTree99.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 771 41 4 :=
  .split 1 true packedTree76 packedTree99

private theorem packedTree100OK : packedTree100.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree99OK⟩

private def packedTree101 : ClippedChartTree 771 41 4 :=
  .split 2 false packedTree37 packedTree100

private theorem packedTree101OK : packedTree101.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree100OK⟩

private def packedTree102 : ClippedChartTree 771 41 4 :=
  .split 0 false packedTree24 packedTree101

private theorem packedTree102OK : packedTree102.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree101OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree102 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree102OK

private theorem numeric310Signed330TailsG2S0Grouped4Support16Direct (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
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




private theorem physical310Signed330TailsG2S0Grouped4Support16Direct (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 2 2≤signedPair X model.core.signs 2 0) : False := by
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
  apply numeric310Signed330TailsG2S0Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution :
  (∀ (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((112769/100000:ℚ):ℝ) ((1204569/500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 2≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 2 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG2S0Grouped4Support16Direct

#print axioms solution
