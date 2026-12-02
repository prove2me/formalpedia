-- Prove2me | solution 1 for Hlawka310.positive_310_noncyclic_tail_2_part_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T17:00:48.159265+00:00
-- url     : https://prove2.me/submissions/36771464-b276-4079-9a30-e374ac7ac3a3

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

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩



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

private def supportWords : Array ℕ := #[933471853037151116411136147366514550647964771482503017318186825539890133395712384129021429617779601938165383626352286266481489835475967973779743010014182677256714603221169374966966260891290854654035343115126960988546309731077791615399536615650517702254061249185201875655960447462903465425296957500159497192849658770327614810431653200978042471515120033056180461696124523738211529502945722563057408474991863888587618,
  943560275485521872324053928492855239892690431072452227941434694701909000051561841318051135222351189024096492201429652292780284068286544458908821914419286651543317958685490342865701219572494706790098349185122619010030690261073001271804942945385196554294560886500820510239521489236812526295892935147721738919381590989856939165240596591751445369879986824760309334589234618792217847518275249132640616047971292048066056,
  419094388525269899773287185861286015897992493698642208772261557600398295896636604083918004142195127321349072012534499663886436089759324717011616241365440430685793682806339924065984250420102129539889295223654963753127503592589527967785295700661648210164153061704941624275599184001610019137340146170004351018998252332763931357096114719595830913947563738245298328987774627129468047272551937440007921501532145036960156,
  450131545719722299302666119750431404310902236591417965304504811309881859118242676831163970873265578622258991773760397905119993993854042031050589754730429683591515903803033745659700431234457994598134393755304086316528629493163605566247756734080422095903294609219995662634837895185391797213179040990888825631688876541446434396345436262834250164032107444084702241448747488278315083655706892830655484168357386674639801,
  469254584827361326045733500138119970673107133157871855027785331813185052342381146224192699428285801773554017593510576936729629095592015881076449122886069036075890889203158229832474480994222103577540900954741587391201022920819517308488973724519289194459987061548357485098694841520859226719416694805017977589006929585913112547279448613436566058810022696639709956096634578748848779315144686116619764223376542407553945,
  865646140086763437340267536285417024122692035666637067483352100780834031508629646486332450006308716983640703636936970341475502327924993004118598128144817862371340257271234676287805985725985147557858400118221536301813973628424582117371852044282768684966286551229569699113802282744444901290084311314750875591497275873424728501566570047564239861387110819901929387926974586035847491489611573220556735912308267247888696,
  967258993711327418533172053986386846059381464695098823785399588246317335712779156123455920186233803214938426028640235492064133556595682455191985076747599914352243356814239574383680221473332752012106018251441079198677012689995975140477326507547732021941614835563311461372700291001643368545897311526689134642984661416952988282345170728785381643587664202768518152477510151477459108209640132455810904768508740889963308,
  965891781975126309111197988750119571454822723787081490490420709221642474843118850254066310865023020105841907809627152338047906077768737553755816468843022887609266642714728024302402887075490000654008322199005115481363903296740835735976082893295098614961230402680146180047444109984735254205743937489018317714571548642289908444783785394458772782913561805743424147630076975160471615397968014117280795049791172779082953,
  1066468263097750535882592411684922371853561471486183266660186282860547163686277250345261458284239455427263778373328524664515978053267745929667556175455450859316407746353828220927224590692260596430439321745819575570852736319579341349083588565676374003070886385388611857099521348640446188369958442047998319685024164827773979398053743116689048170203584137094737555418395786072199607456436646497169991912583311794021888,
  972634809013694294659359476314384218286898795012347855528547279167883323287557781316962360630442356681292182850737285265422843159535953653073981234526837506134397199775800726808412246353037005505933662795609644863180075921692855320163805042228976633523803657204465658478305081854475878763379024513837285630651217219093166238522642590250097114262556590140928550106925365867786809879321229589520127402389464144977758,
  928628163296502167286487603903402959402351013668763624229396737439211477891609744328804461923654850485602474266875292303189614231877127163842819949155549043296845852362067459904786909635598572394084088351143946881854178747603750848457013517264442282598100377709853271559932087303855791198249151959444374711910262662541864849400977537882956532490321483726492169492960468307402045010001754695872443661705624624593737,
  875518865586664482326327320702749481581439990859020350973268336590904400142711157630052256085930037286301992188192845007607163134278529692059868323893489338091978944484607774195619694845495482153443353327912623545412785509279643187788021727540979754258518179816990334628243652486449452209769227290772852105701874876680307768874231297875932936029643356910480619368351963443762076522048279503482882655676299222680420,
  1038424553812049179884528672414316573446697565903236898306916112831555599433108141018405805011626935699348720437798841537273877548326407193922758265782372750802278472700336534953777541114705956130309500516254337498648705257586604609715776960416086714170121939804620195947564141686176988636253507166841216325851742730416475487275764578407189571008694896437450193686149328413296164633812174351738372776050119901164173,
  1150654691390374757147352797855367961848308904173954829813273848423817196065836322889594707014613935576778781274427930071045974834425406609360910270085358358596767652376599812486368345692058931213845089848931299719077828328456753793348491782083274109564356499673205297152698545979998303525601231622907785051832757904467934208527665975794927996895367841409704096744027337089089803787043704625741550967547269717923518,
  748105651484113922602409343945479832575862011598309043617215383857472176193919904066595146990300244492409002159834894084721864266679454325886662841767365021593363411224514075520840970149651861233998398918346490969299208248311084316651631061056418087209060381535270317600003297482618559235885234722081810306756291919273730906920087111444557544176131517542890472057095949315497709682522567168490767945909264062745834,
  832430184781400336392893206719123942398572602100789974900713146163574064633981879598494648775275576023096323807286083681340798279623727374569070469075218774240852395546413605374857634736317348025461844799856888550403632288326194800519499905127672455655147137664828524837293282121992304114005378651229201514624388782737247091284294680728074616113176877509989711461791280718576511854488947440057699718165158436828069,
  849920666071469708288441489230284181662569818969861453839179554583774897413556484508028256855680789256779988366907169398230567793109286267338073576634416158572574483503483085200118180015291276897933387187433616083796294926645462510005544074450271861935688964921815562974555195270014442658305144991935517721882291851061470198533471123903558727748581137932013387295472385661801008173920671508351819945761861988825297,
  1062091983928930815424659701762460785856261416953546474686180192009290904153702806015871857228989725260981939595369192241152079281104334094170160457795621628735584273488169652853827287810429333562731801300599079004270203521003704133391595382129263490664816610207336270286756457567740665307557625523288846137936047599151763517974478544432361560470151151299869833221344653476532404121007083802645280628610963795390055,
  759842246879857192924419081430919098061710937095513889952012913918354161547748462555352131552465276689683806467612195772407419323833395090057601399474671172636908219426334494713803575341003966941849219460936594961518495056349337751358918204071275078113733954255196383293278873497271164492280426298188396388236047971532677787841252640160479530635232616798014277915208389261229976876105528143243177479994514006259494,
  1096413164739507986058369775524109800058951024410985000705235695625349629263954980828821256063960403207847979052973558756611064444146571350168635210592890824964426152356303537080153782002236758812066462787413030931484423432033276031861000919305266801798136942303091980819002879627323901162732114269904380536258023292934443033883143140427086179371500336049781042583910114653866148402143695305223945609150938690842422,
  745394110570557388349676073525008272243105119870773578762245386953947686335213381905922796261280722128316172201425941751961194493039933081708256802064201070048872074902944349318229321417116120483338142615649749247747011949287920085988219982290060989201204975745992122079958287159467890422167276142586461877266626357894447503052839123479122339090450168510908591939706150795697875846939091430942329769423327613390852,
  859064165678742117962711849868271163068523139392931876708392447095816301170940035414875537248609724428523643085631592905016637612146434512185844721866746871845853706954790200720185056315889900995591158944605728365359700523058983465750081009788566306982770984003729541053340037513388398058825471410452721212393912090422784770200466068528092753524636946256714634746383455152125654155369274947691206164521406242129557,
  850759646930094556599081265602856627301026254747126046975061381626777341805092410478172778426305494483227245155414868980424060683139901780461395554746955832798707622301814552485878110733171419600611111994594977455708932107583835676576439348976485295996866112705644051295288513219689626636610928306327823403664661011827015555250235333378849851323369534666011510861927569653866109176006480776311789045937581843186589,
  1116154535998489398312255580845171040843704638510216884620130293008386006333202929592594115305020102332730985350128108414242882724587743938939669524415206048423002443868054522434959101230810658584851661545711444134591645581559023444469894595269316784665294063943913265087443370608581192283001807550516123504694056868076640383779275513686309001123804448325747100174921609073898775760599034048078128813722926809541744,
  1132958540458377496840940816289012275049498608278810681085120756007888168495104886846797260917780485250873963478554854088866963492726250999101833561109729927859851325991698256111926314130176903366067853248811309262813827768779340423229514679765039324250260241492834278829771829534802913933163813387116457103226080814514413667463093941359157028892619651598488036000977360156695405337561945982091072828002940982741758,
  614968102278274381624508900658900916694728805103864391833451411423694487472014223323717474467155628618582179879114929420873259823336718196179553185709180532962238265000146315853292159658622310163236678037805089142920786694043017506624425554756290268506492977692738197183272985116305399512989071775891433393278463111963940019377317086975671045926569732292060047800356444622107942515685440017799810423199819996937947,
  1082997647973887170111449214093598279279593456113189546780448316422526172271460741677244375051793130822998956151563732265482712056032451075526835782685558094539041445303612045960596140780363518908202584428328719327080646142242336292080694840413873077014712798135679776641214652056341466692563916889025599485389701357580527336169788482756683459368598274462422392409953987829359877068640110009096454670076619659971272,
  726550673440671250774511192814055293985183353327699407414003180639041626624099259985941149324496317321328851916782529562126730115659518501836193849717538801417811760385413321430223115337563890317146365393662160720869192361368203252574479292319121758538736094973742469361589986512280276497317750976741247849569858560082054481014317324184221202819338012105177708856107187767871040520421656313231353641118681805334586,
  1092493582807527177991525320748473863687512867568620975524149611814459652551974293788373462705433464844955298014930835759017837019771198704751922249582710293195997422145016705281347561763787080308557668287149517196710255566179864960368857644118241045567298173880809580449396979252644026346255507502409002076951041557610853239321384994695666999137592212663777006034092724711587481599813468730529348159783791572569804,
  1057298600021508537418930502052655230466217972765979217722078039028076437104450190929324503032135061428009896450424813432867489889798142145030586069670134082374930945452966221440470045160425042981251057250624649454999469251865699421700197129903430093006689590521042080973974808867125031576802886654162874637431432210018435541363199829141174801549180771791818953413471036068158898869166286956962894387833930187895363,
  1208818975856445724734207419241773130335949579428415043464806547587555180352602684728158456603236188190254846357508711681579425621257351138752959347563965958758553056642025725502169286838617430531303764262170498227084884739781748250642807708307685046333454952498313241305064089961454497080047455927462525144600794146506698455124037290499091396129998245847192397769232314685840099318091028718100961794725061390956816,
  1075820206936539671692679548531757246371702297807804147189865681365114799576801977608235385014784376758488447324147166218168222337445464320849562749168570398777815536064248096458713840545556477549369630459612094115805442352291078646350452860621745836531493558835942117143551387748459171974692884758191861787138131566067645782114004621694301831815805594275294169664457160419070804949568934057724767590013941368874743,
  1085985081434760083126388712677956156283346000952854012855859935884299289459976609579037284349225164191291310748412530951927753327193013379614310579810968534104279412237407532423430252527792443379677749262311103354682085357298800644605588889046175793856460494507143313279063720389710917935456123270125515871665601406843211752050415925797012076906829018829044023816066542262975289692564245321795330449663618056747903,
  993042667791838012389037404139492584933018155987489381384375559562495737282385147891547398772392167508595192895451852617845188013762387982245196206729207540597686692914149037210566871910845356249914176451181372030118776704321365207195468858014210272415606402914783539957886662285748642910599368308891486093058401842217813038931732948175138511855702737899105545426335747528975791878688564734686955237365915557979667,
  1097333708721823022155057360946320214201906528112206669855219096962985108679468299875549212071537921556067691003651922080316936501592221827043665983569825498327797296171549843340908764804298475011055795971299580689627354328350751826540491755376071818540641342716385056395789346027478186819177346592450557473133712595336476805010622214441739487786535509560329374856612353773931468174306406888476315840445675433741629,
  625860845131162456622255216290787805799408447713846876568257757028615421080862900327485519247462638165020206529907843353506798118051214899133418561450052468205892827345199394570144318762465440668708053780172821324720816855077154402701091269230461156194554575284423492099000646605476438479278615886209432207868573707509235744691642490537015034089532001607509085856940741347134614043708913109358807498236198024424389,
  1213532179046418229504365984550721651626288972002124807455689676316173207160488528244790271491616256821472998184679466345309367616471619735452076640380237381800744062799125084095924444197656088772587481279403850847310777188308629846811762369795983093392758304054963178220494819896137422751005336449393217491701455498972602058897176697557879862992872709440609311100238400615876672632434809489476410522957250217166331,
  947936062982268030204343150010964075593667968570557548083268887465623339722975866029510976040322618968495068892689763161672632440293891965101149946427283179023941086688362069981728002350662067614614988998764345619425913065748473321151909736633875711601007866274160221477632216175521811971634058100051396719735446252712003007165533598613053154200769421204704358162502881335650084306375849396588848259630679941901376,
  886923242298193489231084467508012904288246439599788008157525939116593001020536056958780691479888241872718037984371606829904040710267721342541086322015965207220075700522488151313055791528416713655007909519174371802610742546093570002499283439096478227239193176044132317498637961215337969167831156017837636816009072148894996316155632652819511140316448634767941972795738100358220040040037575755651444447552951531767115,
  939568305329141624594735307280361379267171336848705201692649654893474477435845207220891380902807245319418068923019681088219228846053116930088973495245106853749366071068070284025636698532555799439076228638093759226356911302422982728279878637906272484504973574913602509097692358336833666568174082624116924504525019469746758015939795793965486205445673916379273983203489010136883153103969562390776517829587299549681618,
  16616482926240429375747700194285074309823110125915150712709628074593505098643789570244027083804488681874745818116636899322657872063457733806589831081371913385502899612749535457895605975224947415899975340468947038656190502925197286568774017669195770314213851750672682449980477257383563607384126359820669650090894]

private def model : ClippedChartReplay 64 652 47 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(10079892343337/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(48702294747/50000000000:ℚ),(37764899217/312500000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 652 47 4 :=
  .split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357363422384757322462644134746129001253122548540493892595934517128922502304325930272657059503707641244988368424113508812507083858256900989560254709785773800014485347346591659465631891861378004240748428474867407914587860601923672102150955986681984 (-419558762747811645463951/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356897911627162549068832173494212962859184521956583032187141841910598009057236722025298217997620910445632998999371114581770825182126382443125405865784961480356898022918649638584835162550103935139167452854182184437911298091613325428366438188794116 (-52437573063522017159433/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357475189767302189051165445202996500127189979733689380384303473559822774086422048826559209610222629315499198128246422772826863025253543661341014670180641803775998344764797748116985100035934884692446394700701492476543099170608499110429711290155267 (-104893182761099152109349/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342224346788188785441998926283745241746199856348315125150991230445157552384461889627664387874453566981631204114527934958399050551789455114491188593585013897621077926070804776676575135032742891584904194865636745112453593648811597335064404535009410 (-52208361330663988992963/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355092234156283392680051564733879060117361874062065703421891487997459623880606506502743257046460998471233457783048074800560535784718886901803995949854767652559813400349682281822899437328421630338052662946292804059713442296792973207872071591608576 (-10481873291247211866477/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357597532203986830193739737887135988557063722665508290544376810247967510156298392129009360611081552025441246085567156207519272300840301995741945199250354457493476902829723430120661075028414735267729791718524014893294046289475741391517248548819075 (-26224250901794079830007/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355929538812374897672207322208176475430815977822942385212241466433433371031851966624210846883880795219954351971851026021221600645402114163683568727632883809633325701553885293914844712521063505591792312787439064945365990372953316523143038541054211 (-104844892267083192070821/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356760826627317230975388309991343873953247610743924361649662997124774838218576776594227571239394159442021996555284634712645170861257081928703527803651519636644764809174534566096542243680789808413756598336223953508175835189025678741069488105787522 (-104870863176325156968717/27125000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3347804432991253733369191025726567612636876813052801807001098887416978828729321167264334601465969530150983210928525029472622668893649403309693256391208002047776234738175559086811419099004436044020479166865787858507936146488620457912504907494408456 (-20918210299737700308351/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347804432991253733369191025726567612636876813052801807001098887416978828729321167264334601465969530150983210928525029472622668893649403309693256391208002047776234738175559252302281851474047098170872333017007747214967220811085079316927360832717064 (-52295525787047268369729/13562500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3343483637779541460764324386165347827706808530602866228430359242283110839347643373783993897314740425764692205367460142584118150153830261175285200582712313406609328447760094758859108519512139365409657127667878977133180746553009953869945158367359104 (-52228030545517186385607/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343483637779541460764324386165347827706808530602866228430359242283110839347643373783993897314740425764692205367460142584118150153830261175285200582712313406609328447760094920199534662480577858372387067104181823267727012197580710894601305729446016 (-104456061165148246021533/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338962880275637079299255079833383502327901724666870819450382723502957460380885316094173621242834524965856042150702722968006761651340307994293120376150600733853046589324260773811679270180712396698101710297810179421563447097540872972618626833690752 (-104314829259766155718557/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338962880275637079299255079833383502327901724666870819450382723502957460380885316094173621242834524965856042150702722968006761651340307994293120376150600733853046589324260937348902967388586347242485008960457988267842045367435047070674719480590464 (-52157414546793642436197/13562500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3357519287222126266835111707992580099143389624327981735723212488155219678136219531936355560293697281355566642487005325624959270834016873076020738681172669106397083266872056994011823818947631056221469048205698339863024219032674643387874892347474050 (-5244728036968509416031/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352338031632327274728101593605375059725809024313189104917866316281000715625415318487381590379373626414475875973898908384054434456964648401979773623836411208193631275168916223518619628053249235421751418980876431129820175394316824821785797124657280 (-104732686802389301740779/27125000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3347832980428044854113651315080960700636069570852062051489518440390167906143587775043774185500875731066735915267519717087612410911941994068633554604610659984939858835372730963681901784334431106828782340761717861793266610454582072891104494931493128 (-209183884877279156706663/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338756223922081285778407590132808724801732898789111050660694149353454422406162317003246558034573987018108814501539929685427037290835416000552794984501669168747680315502231171560403952519260409053885010810614539310462502201775668759475381795463437 (-41723347405167880833099/10850000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350398238511781240048902189566315565766579530076310555497609289454387177601441087839194004829927919475106612344767263450760610791202758416746977156501910955899950219891715494200778300198980940248470778238088456290076089783616036189080168296902922 (-209344172486106418456749/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342989761913675209510942310083789270175387156380032213624722491875116056090371127182742303141706701343369008865086018825190964248252056580304966167596254286941949255632265498547328608300095972462962423605095185770995331004591672144520648914485514 (-104440632824223205548831/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328766652705960172375854783338628110943398529847693136984350249981372387599472372423625825743442197228629561256678592738665637409535797956978463069627939555563867681377032484662540929718436320622397335178077600770190813345636668147770359551095050 (-207992556501011064564891/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356148306989022017722226900896579043673998814559182811614789687058150026721002634863490215576119215691993457019876368227797768956629753265156413828418790715991215482586453340310701726010831207569692376408110067080625238717697503566960225654489356 (-104851726823068957469859/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3334246953114914575632500676707921518646485265282593210606363852802409082781707301151036962500464825572607378975081909096505309872179383331211458826685164269004351330851070631603772748563516771312991785256195264486270824126488067825565198203568400 (-20833498677217867656651/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3322372704085044240021394061033676971341696125752312414555482975279763535400626220285655531196702252344326952946182365367093804395551534231913488865974773605450119043699280169877839894662383239975098021201962893145352213965601197908466526463975554 (-103796520993689004987123/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356926016266119282447083724955574176824713195529776781274318819968837572675532125223870718694664048523307380445885322831726396782278633537233248881868335510732812359806136650156758859113261923671082622771331188089890855407008586143103288296685842 (-20975205020627102840181/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342143418972395630620325278311572617288859093712797977709634613196756043913392364512946407271861888901188952581753242200182748647601336812847035736084096769956835655497467467626632453352900599646071509797548658206860564152371562236275034364920082 (-6525887163745756319493/1695312500000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3354477448434958519655162096426567871332715519872608199157974656067505515978477991897581389152857165719325518988817241055239252592473858239356718752152418750039993744799021741562859008808387795155366478740587812589870984338599914565745362510352514 (-20959905871832908456461/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3340499024100612501202413189447535092930035728965378372296570983475268561357249692019875344893311960560665250268830432122082999910437378651807532795807456747384845310298515743295195277439148496458774417924419877456329489879176124999086116091805825 (-104362821307672028282337/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341162934334517057711042676776134458099644314121718582496679914476400000231189320676718343680840947796486166409657346203961491832421786544524500409010976851193735995758214050754523018588541065337684194620375825281345142926127109623832893546905872 (-10438356027061608206277/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335809847138415045698856146050210928721166897376764537196729866370553023681035312245621924941953711496697206762614125793536720187790569795791222578747824362149724306260891597086976723944233781975621724433439038679357438162770268276306774851928336 (-104216321816823587587071/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3329763651098332764035169355316500986232576276851881600170976458460362053172595949982637082857752533120843074920169354212629870078007457654069781063176086948430849143846931372663576646924688891262490055655406651489201980607260986758265977766105218 (-104027426938693795379691/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3315447085500831450523929334959890170013201637684279809522359224392942098451629107767797632689102303206903798080404043829973566960422644933088998637477629383780011053981703723440522389866083521934880563699315734304205043035181049544953793419231506 (-51790078148296228505703/13562500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357589796265367580154433625594260907176350429306100812556570908038467483482787246687441361786444445928099013155426642486187234041582392960105393481596322060458733350984062972006411067793387263979152458013209193079895636372372198880895422060380432 (-104896766728959905304159/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346153005447998347886778533004004190187587049519726450615977845597248772111960219228622193049556650491723323228923613711565124888510817059727061541098264288473573897527342669805045478222832248125117869963090694894158968205694505385149198347092240 (-418157823948782353092483/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231119415849063293736003766654557559230437006302255081068981607077354863651752594002583751939701489677025268391023607431220752147917517085578274261640648302519841577274746024315363149842443025231027613636651119070049680742790860632890885859483778 (-104653473831678580172729/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3052714345473538540533494684857152097923907603346031839774774230853820914870147273119920694527019111905157973408094865986933875270673784038592311461831728408459357621109096528988002130495419372416626605047660964368909711607747696820932348555378962 (-104546471764342007749337/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2975369363232633075113182978474340950988108111551567251959258405462902115134001623779118429169222264469436159341230271267827459191235673740032564754275597906618092107275761253857612891618139770305202664748422083878669008979575230162277241249415442 (-104525181379472731485047/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2617906460334308930660161548243164847575430330285187953146312656929773766652410594983281940235260641030386018512670853484941371584552019703632407297885811416181506847906514183204820910813787150036231817982359386919892563133142517504682119634698514 (-2994996131457082712941/775000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357034215219065812900983395805674870483821235660403898259544387625690604475559974984608957511653068884217351500007612942729179265197928060214550123690710291977782083154878948867663806381363365785524593024570739333484126052886175736605826193313920 (-52439702315337105344367/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336593182552690058618408432255455095659500072694690948280244751183608630843629360058092953988276040428565517023165605821661229459660799332271529191565274245908932109418342899374702643022202009114836831805982932256961299039910294146113425844457601 (-13030099239174686250213/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311340031408011183058934480469175269857926234310021388865139230338567832373842648116492999489594780568974336723556389901170368572789175544891841854326189310409500596148669436865546003372117528160689301515432038844408689807900591704378210394501395 (-8276147328957860865549/2170000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324109904173328583598925914423275406125702726285172011638532245766796671573065305160600062448986536187127631822620521391470806298408590358356818843401551351853579263480344911154626085324599094565462017702442866702531102612026548954158364470100243 (-3245337371157386670729/847656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3330995723046395145259252942355561135158941150342838566332414702231568970771030168956739702594746560185830451930976213930245918483446032105596701221274735039908237565867757678939228281439498010176323719481729838301960470292426749416332931295953175 (-26016479666757268885389/6781250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3349729822158747404820907332912088007331408895168523454273336285247932899560126222806588362461589039189612925441732727477586818384837619832138041822112597413178275605424700129229663815296728438987943465143755172599960686621351777876598576071643411 (-104651203540147878862887/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3069292227512521455430775681702032185503754545651551075862063376307274596266703944365174569908039865708396661612497179022663839697395593990740927889036984710412256051923317806188406275950483436187555160818645817400114321771833928251070581370073219 (-14887486500494584021769/3875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3206688957031971845341015355965366229344374426967698352324155005618800501281251474383356905384577774778266705799927780379704377058517399875155565308029579210908312545920785147591312751974195751280289276222749521705833311205185787528605641115779357 (-3361116510069722445243/875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2291889001858847884030102624493105679691651527912992742785748798638314066925776791596193324855446329580973480472418487187865660655534938909897633474259320492928648152348189408364610104265819648071216486140511221958035691330108577422483545904415006 (-2619837369777224518123/678125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2867605367993695135414061377291766852768283406613332618436226519257704250496807120506264337410447091735952298110676170595960427800534801843466427449082009914173847008443632259257228911348273043126822810822141799938289129452578367074505026651607169 (-103897996707919244790709/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2479248929101485460453936765532844837534686688173751196664020415984500646875192835679068615670627570039186005160645604495634570929102781815898947051677293822691599546228085173046145347334892964754173475693124333886889349540889526743064871212830849 (-418754285829815497011411/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2343658111475295401888302613100970714528007516411676120137500692731218723907649307862090982316703598914621826895296145745205247469395984382037712627949202533223986173016007521637866836662242986744726205510369600726110372010609909349391759820984606 (-102782824302837870551433/27125000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2764423106125017319286598839160901063490020444941068935660596143925368126794092731127424798846240301129880485483483330681366597184474429991653403965447786387622334113094340938404329263101165199693126440141113477287327383550755447065938569441132823 (-52449379888227950022567/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312383743297726303012669123551898441891233623091284739359929763274598944990864324417168881647338289665774590779136598654595278845760728123631803433768062649130078278855492619751077815197877619569935525071650165669259869150547338337479713198784791 (-414438430372074605764611/108500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3355798288325158923314735834217647748113039795777399903397211383140467434705990667930345405308631104807872654406585633265128406991356588087788205145992256368124099424015461024696607740846086224028063368815173715907905195626114772898940196542038293 (-26210198378436966407301/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336427133365152268191343804045754140569956061693300409451846579317761340520208362344585853188655384388673751292960290565711981260067287513572627854934268533505413371816102042864155566453316604961588693909014482292675800124818754227304697600229668 (-13029450663957685144539/3390625000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326020576824594245111373123508319185464253791655208929285801340131014332687033719851966938489858936794468138677598363704706539075459074966688971159615386395653305252298090917091898180353908951894450319194177814249936105597073819070450233453072513 (-103910487822084914138289/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2029499273870878202386058379372858316755413372534820023413944115913477496764931477810708237321171817662252944923833549481280377277735547107605466182738069671051050315199977523403779659303598263308985044209493295179203769080076797211535561594323222 (-208902906011580939928281/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3128645317950702942459472035873655615196382899522223349103879364401981196193099539206074167900919342058299526252315883314493231037560080159209140487412889108995220592021273068638843611099739399115565200505891094408929952680907194305105851966636316 (-103399542335269185385743/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2645924102540838604881109152004623058051897914791188278304913789205456654073775089300084009481790742724200404221824938779093432438035131802703637599265973952978621635587072398235256047751131370985377523770224329929846194450588164007894305720819990 (-207985446843856143575189/54250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3062578136058033331635332211086762268159868810909414922125622167768681667573081010031605500584585147422145554400981232155014783443426416852613351820533440277796328556862297965361132537451209432203106644696294256105282834771313751283840914728636544 (-10463097229298692399017/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2688605359658555224757796204308749603309330816380198863877242725745634974100502295335367537464323585303723047068326962964517207534840294272629025597267946964903583286461097657476600114754549327876134242716951611172305127840716991042264904767692929 (-52423460848025777004833/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2852657502920374702289005761368582516993805549037539684153220316927316732527437989897582280258246727568970638964366231329855718860678642133537978947583053954703280656313435057800216208888012182327061005789484635753982641218354443682186926269743391 (-747082893207447311377/193750000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2962923931044565473779832615248707928916514754586267986933687067532741818920334235210433190354333122299674272685994872244985668265694665068088063844820619539365880349580356877362691200161137508515450041350286679214943046938163288461492538329874729 (-209790602236807492737701/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2561725938231884012381032877989931889076709164492250458926835500523979765708029496073536341928742028051659185806941376369197822705994717870315231285437341089174227934328570792903552414183987612911941652059639661184527037976256831257118570845982851 (-416430451806996504439377/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1186401233255521163311768829901038853054113064201146603008553346385289623092468134178549983468511697114051786929764753473640975728611802508684300033958462736288252841173706739808935722149419014344363259413531057439961937882148787755955442260201767 (-59417179693639151283527/15500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2862541792439863948612806913167015305652268124874659379031472183625058901162247674349025380601107041851915033123356343486267188409373681853828130232745643295760275114737130391556587636410885934017324113551467994457110201226553884528784377352130848 (-207675538480906240199947/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2795263402191165284342304980905840270227767914361398302447558741331946785215100047737216925399377936695495237649093275732563121204331015411969119466922971040199405262361355135594389795239138302598128502409733550138951918056982010842533901646545025 (-2609128728048972918913/678125000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3215217764242527314032325499682646669856577665215230920865701161202967514129639164146077945950027022838153761758330658694872251559630011537663056618416958144059955304591981698650136410139869058557118903706291229509782763734355961313526313967239453 (-4194023445312874121083/1085000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334214498638417054167957455341766916138395752262653360420312048720582083466533823675962590605824306593054664030280360633731989593186973450242129784122835078248631246109093997611509301839407697896461944758551619746066648659930172101983984201244801 (-208332956473589447109581/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1297160286992872383943383518167669684526217308312145399867402866652926439020174377898374251855202558140389452086012331067051932357498154721370714249117800798546734467606565559933582883925276148301343665987203152708308872752790398600157999074832670 (-104640369613183238273849/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2980868287197523758723801343048651114902840907729201089540903357873622973389448764079908822674699566712309721106621202892320747435240048284344414810729507852330395566014615080480147089934154032095981352500355619407422726294062976117528236087394433 (-208099104988294513058819/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1418286722685987761745127901518034672514376657578455193373158395103507394658011048645848111009254738986920492871063576642545630621154260221259743328769935693562548303290955933753163415632669690386822025345981642271577115866947702986699991674724638 (-41778934203171020298357/10850000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2565762300952943418135447989508330635446506798559985553483311530316111999197163953977805237771809641966924223909960565411831419300244621580134119140873418052228703586324084516708418294668724318605489218006471262112386895733972618202651709298770219 (-208547236508194070745669/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159843588344166431128887478226428046629791172712985634448238498723277544311738908755229032473453765434074225174065270498489615631470135253391416483123715603423930563691609950007016730312137758890679742505323832082690924574007625549673004072112427 (-104512464727906765701519/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1911827025935582300164679186277263727275523097949282114193725837660994699592014877046694832679546078051394815265720183954180192956976990703555141466832019657492610911573086353913033332505348894110057604974341328677586779078516265647844398361186604 (-104547925663991052882029/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1048277377599710098700103234206812441389940186847857195203234803946143726445759843893179042594424560252156365356901196064085551369282090573595030550363393814259516285536295365414844405890786015980697613423653685975279872619818754387638648288157996 (-103847789948937980289469/27125000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2404828235846436722886391013885075554109911960271100624327699554571285162989504013374154824583786049424363761466793077603421138217549891403246008416507414830977130557023533249134446919129101807402811875514193761083210326404626233158383582258217259 (-209789053494954779686243/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2122943682068275503740597507145317690407132275371527806562400002196696356957073502501883448975016292163266425959306786218712527127432325669962781021664714224276220732535259146199886031049134260833450481141241081318571374696301453623235063467761964 (-14939981536985830346327/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1220119611051261357152075614941672160440812706450412541954486011169408399202792686552474111200947647270907183800968391679692790574327844231364841431268076621703822643483110280193779636568573874675457753311856855646074389806221492286597733684683052 (-103978228638707582547189/27125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2485437679997002053596958453908757392451079264177685643841473234671352507013671336331264280938304134568528638679655631861106216684196933249968732680096848377370119086938875672995790076090873738201559017083182832527730841612667324601225906162581803 (-26137584117996622736523/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2314546836760979647747507545112398115891361860486571125305643444428806800987147313565423287913928730005849394952437583032981894688883267173494721417280303416673662824402327384379782075477974510366039907938879924175809723660712396801384764364112173 (-104831978101850116318463/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2318835307730851221563862801290935045682586818390185547471711710960254174841622338112731308403958729947568895595738098963727323878872641591391857364071971553961038121800589727249335511034356515639570285254108358261627525051213550769069100533891362 (-104027005284781440365501/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 899936066125147872981341704939186173543602465308971550123389983648315685857906621110848711416145666331750331388690202020976448177352506453646576936493653533403542622353200534890902194757322241051557309249162021380858364077438754774730638603854115 (-29968163398563765795183/7750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182125476536331607518191253466762295279229308199083227171152829372927214695209862194503215457578913673113782067653716819558869203751705222467849447880372006838650103369160946195412370762198450764874091641174613665768399731131556244197660011348251 (-25854533532090501900223/6781250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3014416812953744450155703010885515510279423191754759818706431830144289856244536482839694143790869448474572830570022477429407289086173946696635955370912719738960250670905779764311727022745228325853036049197237815963415946438985550724141310500225316 (-296802371118332908097/77500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1319473390758210009013274320372689102845935705675536973762350499363581093800348975652761562695668392854413525002337120322554224855389016115007675252667023831609662607560649181399162560472966337914614303593735648714489688117588595807571020773396758 (-8361610387523284799889/2170000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2170953932970569351699370959925661686640089924939855945459414796804372229810465680962484156538519709620221258497966009640387888317542870377275173197959862836288692843176919266695192986911651236259339242653792279836714436967186263557856910939590786 (-2980310599141086850123/775000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2773828861421221899335933485399852743980166993040171239300039129989170609852547446811347458888378050290806782635969499249982499073225382632154592618697539206728386118971450915363735456027137421449072026911445521747081581347717795833587747508273442 (-4179994361567090645337/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2136793095951504539747316904585188077277404542087168646496697872366245620303923012496850891169558546361061540585634287825042900200920969825828038549933519569939884837468264016520777393951000974116006851740538734099955777701178168916025993811280163 (-51854637526047467367057/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2235713402626453371114825628472342374650213941735685841750904288677886968183072555365474639913567495199328448964533154845946781296529817663362079126985249079128951080635131124845302861968919744518257747708534180528214681874492353630495620588716311 (-2057867644038189529059/542500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2029629768997084048368893318654360732649744440440790023033295737694873739456742561826987601488276532522134113153322573256098751731043922992540899710845097490185570450305124578819844132826705299119394566383794227619579766846258207836765772715475223 (-3247635137114333871807/847656250000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2311762081186516780999203018525247353287415159324291676791903905146273857484992640685374544881579810221596070418650984481967029703887831112114619975942511541842618797607386956057954146271655743489311059330288520447375653237478784353117312943210771 (-52434793041253463459757/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2075525790479390038854166806214556540629800605479395993173127133238667569708980192266407874548237076342754512920483157542479244587401756932469661528873852955919643678458125438894755095933631868241035969767087720353455837317963967229758418962956418 (-167452850887666968709/43750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902306247390410516482370613453857533041363799406317433411573317528122913223299158797947910995049006881216245678409662130475442325307212604846100992519968412270430121099441386974818060070730828532994926652215620465394753056825203331364470076555543 (-26091975948885371940441/6781250000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤652) (j : Fin n) :
    Fin 652 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[367343135887326397920375, 454874266637130370231217, 467296275292043952063849, 676804106476614334432747, 746633305428328294231018, 669979153358158341714059, 734886818803170221121515, 406244308781022868541156, 726098638557244427554353, 734780876041813758049160, 482597759489891162204390, 328545381632969289085493, 926082128173170972619211, 179592896862128279141606, 689197561203754317604513, 692303370607804781366977, 797785280035574640066519, 668553800099780513987174, 349941388960388280919670, 482843439856608187578406, 747156371497509136492386, 1124550415395658354949183, 489549425784067017237507, 967729957482920861464811, 536493489546137984743226, 398865558822743725139786, 367317104906512759578198, 745454659393343756381745, 652953475247020008055267, 658026473875391388877439, 669584890261832020176093, 724485161012992596011446, 735300105078020041891066, 469312717043958147520148, 688588909604329386116992, 486220004695083982471884, 746083091639978088189525, 488477857313287528064184, 338234065681105490435968, 744774687880995751246954, 700872478083956642987307, 265324840282847636382681, 821296898378994986446604, 644589660076472826707601, 492159549968556101375394, 761772263527594818282632, 759380257746153003501010, 338053579315082391370527, 678283682888781923192212, 666327724838502246799686, 813444129625786648657704, 252414875762196283180731, 471552105268446548296876, 687785525350571959090857, 361395124278602625221942, 489648991383253647044702, 784618358140772815597092, 813633969531127012119308, 424724252123295757274146, 440837248683340668585140, 818405209134527872975518, 802964109399212044333316, 263226144855400552900523, 262575140490643180930899, 813208393376565994022937, 400287793477802440246366, 416871975067409131280551, 799971394713323394797937, 808839526950366326130604, 822859570683666424980892, 833429432940172513433920, 245916687343751333838370, 823986501526293159877881, 248679465622153258228454, 250323927952472408252471, 863994463141865151952514, 868507588314734145928880, 197148143129408847466770, 368009161656404710055160, 219168169200204105818358, 873654107791966343823121, 376874749680376032681379, 876536966024034779794696, 878274062419268110423675, 879454361808593960465259, 729125958063029998541568, 782896991844246449173362, 219708025790927066467468, 920560984984869785915052, 178384995398836181985003, 511095169020150039987391, 761203675045146339780774, 796432038443222655514129, 1016018475980832622790640, 474156121950065754990506, 488428695781918520916310, 770415842221089809272661, 991633011389546454102315, 140729371305398804441620, 169642480982546875156449, 980525801691501085103350, 821886239934875193613264, 264141672446609797623842, 208720430210623479384938, 565316057888474850685527, 164107375205905006390166, 1034150976870328896769948, 662647959633846708151317, 563111402679228077527518, 461738365382967590101543, 839243612038309997727546, 801867013933482994781272, 777484003092168115266020, 55526147025808478477782, 111217102221337386783118, 1074378317263002619448066, 787184418947385611773429, 312643603586898410719214, 722738305708604012193760, 400584870019143365752855, 339361910205703948597624, 658008008226152488749881, 253183189933610449476042, 355580020679339480492919, 708098934783864686278945, 205561190313662520407491, 717218778084999258395490, 797335893603547258341473, 805475068910616281583848, 815678352166351015719805, 350042718650560719259002, 319461565854594875764214, 493936491093221356063864, 676955624777145187152723, 156604468108876055632659, 509549137729944162532079, 229359201263405923933328, 635406045150580563070220, 867061487583909123052940, 893595723282027855968971, 744235986001028815808130, 2131164124544494868124, 689908539641863404026712, 1151246238139780212307858, 221241536002152272607449, 707628440870508100193384, 730952667246426463096721, 184278187506594279528417, 523318857970872500080761, 975941502532870901791423, 549761814230734331984059, 759029981279469821715739, 786117961933200254806499, 1486052608861866451381782, 94614541813205290222494, 722860905133984163320560, 539171113885468106470379, 150152560456053622875227, 785547919185133638355535, 819761297025421444259729, 1437501983545383606579491, 816513156675733954606304, 2819732110886519215325, 326068236506276619604824, 784625997253828305965384, 634084976671931690920918, 200047867262708475650418, 734625215105299639680596, 631895038009090890229932, 317716850805465294950775, 762306590065948298918884, 560206397036113621739738, 207799895998992803617776, 383625016298933371208107, 627469512899500144992217, 677016674506204941058586, 654076913294876110529750, 181954798688676766585198, 428118669849640436397368, 218471966485998098199986, 352514011082844698752869, 225845685461438508131828, 631514070925329390989471, 1120081278896004097393478, 268644314755140362562811, 84618732678019510175598, 292542144214849018789804, 977559087109861181640150, 1068954412870143131036271, 96457093180781107913300, 1053498112845934384014072, 516694386256018631841896, 1123877557512838362299704, 1075237042568848147239567, 344219310213166364194421, 325739960222516151366672, 1032044841747204016082611, 1065062027361816458533134, 79247163801497471795500, 19342496310107878349654, 1228419042340455200369212, 213955536917270245375763, 1174029336659981133293642, 100210500671754919288858, 1135400989372576257565935, 1212574009661732547259656, 316528153771347082060959, 1048503440680786413389684, 31438714501806662713734, 1108062702850687547405220, 57603637954008061367713, 230290616018769457098138, 1133334323816041585173818, 1110105009410074704008115, 33704801973107993147716, 1086650212726698215147470, 1239947281512999553785866, 26700748300717067347752, 339943358381395756652205, 304914504496964286276745, 1082927140535656514990430, 519869964412664655320636, 561847852649345872140069, 1477167709820362961237453, 27959231076177745020041, 29060363095243905428578, 458877894208710613155933, 1303204844436479231036450, 992827798239944042670128, 13316465185477823749, 988061477056886302822340, 758551974785134234078495, 90279290479090847651603, 877082645371998522973140, 872181539825981528023147, 170846863418093070221701, 947291217236268799389860, 31873224359611500687866, 164457787279236734393181, 194514144393341844908538, 901829846805049659081593, 37358500323675786603013, 790503007649247567493674, 279608201184974547143372, 229645644392694715240485, 896070379351454909621980, 834661270617840562054419, 29651075747087842805859, 841748260960638384380680, 31995451697669559143284, 34654611086783614392482, 816754003373615755692911, 29970760358792780787807, 1128395441817964170596874, 15684566900243559132138, 397112664959461708468479, 703304654223617610257452, 101729168685702003280079, 689289369281942753721490, 94231666365502740216480, 607086562893659334573509, 199711210494105581917690, 728280104190155491380667, 617640407949668304588931, 943931934132128290072613, 665750416501815190619817, 952725031729359585761822, 46121350661224127442981, 433919700992154222423391, 1246467541101421068263135, 55928659768969226575087, 444456158667105360455247, 493010404811846762979000, 157874696543985609068259, 398321323185707597326877, 848776026257719697590056, 79806725289757917522786, 897269777781220043308244, 350707463616795714575119, 370854226131384432012739, 399411731633503391267949, 522921422946808938839188, 34569451788302678033383, 315061730714475764317090, 1062868503404000927264702, 1101438195390294315053761, 1058536829288905956625042, 1135014634372806510305823, 53323655292403917963977, 62967573631588026244455, 268962848954963885802900, 1104860895004490665734317, 1091946711059500925458188, 1245842618477984286050168, 1248444963490437061182, 168999187154834589061880, 1144632327340407513617061, 69372286891148897219161, 261255460848678818493036, 1110171193412083841818608, 1115488971827033060191145, 16612545481298901567534, 975985848057285166006544, 219929331989214058218135, 42959341803050292038855, 1105849273182274342115584, 239564971972382432333105, 1082530314650296058286026, 523241178998143997884263, 1056738614236768056107690, 24078738814675941151079, 320681772222035086236970, 1202218936461693889032043, 419250831175493611045419, 1508138782094235611090941, 2661366930480964651003, 316345401107865477984701, 1056778484247034291844845, 10763559287888749441346, 1264235103118548330140206, 952669474430525068870676, 796417392219422993112415, 1546778423798593278051529, 1098726321731945063777145, 136982967986933875978648, 560821714517180512060772, 1120415230021633055690169, 13101864848080125031007, 249106440232935885681859, 941788076533004555989323, 213318460118266032075611, 314634176594958661028981, 649357627146705144324441, 768071233870993374023781, 71505642864557939018185, 188783715163398334297383, 678745408675978751542626, 233418205764118281990287, 50170958070628693499490, 462432873808257219847975, 813712513160243321041089, 1002351325201338844095624, 19143232858251346252, 710289816199884556901225, 695925477402300488655397, 5093690893594811402813, 431061989543152924728073, 1109366165899665628575981, 1053296099322270991650, 420526394722668693106635, 431294898098449332717380, 469864967650573925975617, 1150133488523523058283828, 692779605275896506300859, 1023250351545201492390448, 270948700994732598777, 416072208533801366807850, 1075220408643844157, 945178368222920255153144, 502772986204998357386098, 12140257410864811437447, 595134684403667763558813, 951881249987139077280039, 522108866290590011663322, 579919813452004540232475, 19089023323677914880184, 966673322952160481561604, 446769013437790279545787, 495217553483163358637392, 342902406505375298794346, 80710279819483310536170, 777772124423094239847724, 324847961060097984658443, 402630444691460894059214, 407327389141766795423213, 414965822619530782718393, 66637288975206555811970, 1420699575945673310522237, 1435046999541949436168044, 32554528884445284919827, 1363717189868383610602792, 1227711130537169472688356, 1980131126082390078457, 1340521865783097069197827, 1721642374466422386183, 1339001291335164151113015, 111571101572830349783335, 1503400871060242001145804, 233957411650611711811037, 1138403377428277828398960, 1266809847555343944101363, 244299222213221917689, 148474029646992075244457, 1295946353498960056419163, 1367534657325527443274383, 148592293635994198129911, 1365620735520947737245060, 1355790311310699088246269, 1359945767327979103685525, 1406556221944577809444810, 38946326606739734796462, 768574289946419439177, 107435357611837115367207, 1561429498001536498417756, 1468899136789500166410269, 59429380587651836987016, 583423487312285327, 1632426261119462121849958, 1491601367773505893108032, 1610414052295574051216944, 1517906010520232180415401, 1165739055416835025897759, 3403342891222669198001, 1485432751730119053892165, 1537062161680326952284896, 71308991646860316303, 1545888009897058253373557, 177263831910813944471478, 76715727057973193222545, 127638820524806628612, 1541690689510105109020950, 1560450145290986845356519, 1661966091698897445475954, 1627583612800412082533811, 112981432266197432964006, 969115156275352303564993, 1092581217463947846336, 1076139279438702052045536, 108734102077172657168329, 19163018953361062077398, 933431227169323721145967, 1213203702837275276249018, 19793544703285087469240, 1149143470944080665801000, 1257202786324333311358961, 1262810650565810646956952, 77033032031079600547940, 91684705558015086344, 58449255861019636029804, 27505037514257702202287, 1371775048226266801614254, 1327058987940884708902086, 92297279228233404509913, 91627144483607261116141, 1369427006632592857112, 1313237927029918796965550, 1193673298614895258012245, 150495260286073385542553, 1092036067488363207339993, 1133775297471889366389230, 210903201432790346222, 1264172561109412745321996, 1193233062743673458063055, 394093369064347444767, 89388946240497036873804, 1284640538370316147453476, 294526013775527706383, 93600945220906150047029, 1269926680251255446708807, 39314860230794786262, 1104464898340987297559188, 1169025012130671787315435, 1202836885180962541921502, 1249256963257112224157318, 238454308468593293853386, 183366224391132884145361, 1048580469327729982385610, 86300377124145360755259, 1180287771915063545798360, 1223776655575126932680089, 1508415628976271024457400, 213155663048763054152787, 1490970802362801255868, 1339347419511779108618666, 1409479706551228483593991, 1640556086122541987925241, 330081305355726663278478, 11616737160180693444514, 1593522038025971041, 1117319527204547782441440, 1058475026620556542575973, 1089310020240303671188359, 288367575755435052140980, 1250285707716246027111811, 4326918996313902707189, 366265261443614900409759, 7132071433516164327439, 326322890415656544628835, 1339242575915055313948649, 352167913611937882965304, 1565904689019418708766724, 1634734931424625308629458, 1078888348559150680744803, 793431290017991363199413, 330144031495577691281032, 1716762486207866607216394, 234171549575958721977798, 905232088393725383376913, 1236014272377156805433146, 1223538976776578895094076, 1625905642347543395595583, 19439184586766901697364, 396388613888336540487178, 10557111913491788203189, 351373820015667852902921, 1726461996813230484177918, 358770640848255966812064, 774484395721281925780318, 1538619812822674020749, 325425157496498486994344, 1161360727890994759871136, 1186174751190018085691833, 287608413669801034384331, 879188943102870305112166, 1442627061839403756275501, 1346411240664763304339659, 837433791647624621, 292420959971585519747051, 947324243630413473388979, 1184403899788963187686934, 252634776218865327738572, 251131744885493324160596, 262890660976570236025564, 134439509545836601, 3881993662103702203, 193041847870619822195856, 249903847449506090791888, 1224510242143396579093059, 318807029228002260253687, 1222450255402020123560215, 86766537799234519220, 216624929271464556878149, 1281515414919672688192432, 1185333875104541246548711, 113915021520821237614, 266517806611570371720556, 258512370125095599568855, 1471915771661459918314138, 277434045085948094234312, 345520814570987638596483, 83920198997027308351, 1113307752213481628549721, 31912450915626137886, 888811694238078377204573, 1215882043624682670378213, 1150642723569922834248124, 1152574588109903345555933, 356926559464135965488984, 1336453457642603816704490, 3530183518290056977917, 1362142209338901260220771, 283413834401592148632736, 1322389854312353521326549, 1287039606043767788937104, 239107531630595226523606, 9201836883744820398743, 196521419702490310435142, 335558654614308243140036, 1542636340311470459295, 1267760971249112836200671, 1247380003191915340446995, 135405434371888258742, 1207328793566103946162819, 461540801836625609794088, 1383967388479542349760447, 4712594941072367522517, 491197490873277613843608, 915336525126406466558023, 431106033596891307335899, 1009618500111993301088666, 1499237995623067653865088, 1583254681957154926438512, 790201590937569792902406, 1523024603833280248532436, 4709133176280173685550, 5403732095623415166097, 383282922741036509960505, 312612797738519736279753, 1102109263981633563432464, 263698923431644688535, 373153875561515679590051, 324568304483175883708810, 1662735306448455653083055, 1140582957896378494573672, 1081120490749760586956938, 975144991362284685613336, 5582559528883473738540, 475122663014624863153582, 721146475226839758694956, 5309840321084154869861, 331691666863359199583789, 1736668775292122152961957, 1217929708298267537611936, 279179910719266331317215, 1506891611103938611370646, 337375983725613258055730, 859237215888508032842890, 422775329578061861573767, 21550253654788813456231, 408968428017931179139400, 1419388397986310598544308, 1401527340566788713828468, 1360183699011972033976519, 45783384747042920661994, 1508955214511237365656359, 45754742110007744650811, 1591370294563696357203797, 738586254157006562689544, 648733207913101847674232, 69366016991948123797253, 529449157253916143835250, 1558627844832206799099548, 1562368696912640302072522, 1668601172881377727942174, 29729024354309509041808, 1210837634359759007617905, 598074341219825172058561, 1430771534631832889823812, 1163052139927712790150845, 1107143837779726322102466, 1502869086175577325438425, 1595098032037402119272718, 98443058871153335978549, 549961575537254325866660, 49609427867593083742624, 1034238203331618810507257, 1063759113155492495008793, 1039146166553628521769593, 25689025675960904769199, 142744172072534182124130, 1099048622268455222178529, 103953714489864699776731, 79366708330577216941281, 1088060902192578166354902, 62174920808231110242127, 432845612559924230201712, 920994104181328301335416, 1501535606295231757543946, 309237764270257251022016, 711695850918377985182517, 17973709968075994841635, 23361943158009421196436, 1222370293244571858938819, 13903537177666939730530, 309958017053040992355792, 583041889529771017119175, 360652478689179648770626, 58392490750858352411576, 957114150292057458858781, 1249700041569822403768902, 1111992232943015274066384, 11188967401693294305771]

private def directSupportCoeff (j : Fin 652) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 652) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 652) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^127 ≤ (100000000:ℕ)^40 * (directSupportUpper j i)^87) ∧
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

private theorem supportThrough652 : ∀ j : Fin 12,directSupportValid (supportIndex 640 (by decide) j) := by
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
  by_cases h652 : j.val<652
  · let offset : Fin 12 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough652 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 652 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357363422384757322462644134746129001253122548540493892595934517128922502304325930272657059503707641244988368424113508812507083858256900989560254709785773800014485347346591659465631891861378004240748428474867407914587860601923672102150955986681984 (-419558762747811645463951/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356897911627162549068832173494212962859184521956583032187141841910598009057236722025298217997620910445632998999371114581770825182126382443125405865784961480356898022918649638584835162550103935139167452854182184437911298091613325428366438188794116 (-52437573063522017159433/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3357475189767302189051165445202996500127189979733689380384303473559822774086422048826559209610222629315499198128246422772826863025253543661341014670180641803775998344764797748116985100035934884692446394700701492476543099170608499110429711290155267 (-104893182761099152109349/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3342224346788188785441998926283745241746199856348315125150991230445157552384461889627664387874453566981631204114527934958399050551789455114491188593585013897621077926070804776676575135032742891584904194865636745112453593648811597335064404535009410 (-52208361330663988992963/13562500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 652 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3355092234156283392680051564733879060117361874062065703421891487997459623880606506502743257046460998471233457783048074800560535784718886901803995949854767652559813400349682281822899437328421630338052662946292804059713442296792973207872071591608576 (-10481873291247211866477/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357597532203986830193739737887135988557063722665508290544376810247967510156298392129009360611081552025441246085567156207519272300840301995741945199250354457493476902829723430120661075028414735267729791718524014893294046289475741391517248548819075 (-26224250901794079830007/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3355929538812374897672207322208176475430815977822942385212241466433433371031851966624210846883880795219954351971851026021221600645402114163683568727632883809633325701553885293914844712521063505591792312787439064945365990372953316523143038541054211 (-104844892267083192070821/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356760826627317230975388309991343873953247610743924361649662997124774838218576776594227571239394159442021996555284634712645170861257081928703527803651519636644764809174534566096542243680789808413756598336223953508175835189025678741069488105787522 (-104870863176325156968717/27125000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 652 47 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 652 47 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3347804432991253733369191025726567612636876813052801807001098887416978828729321167264334601465969530150983210928525029472622668893649403309693256391208002047776234738175559086811419099004436044020479166865787858507936146488620457912504907494408456 (-20918210299737700308351/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3347804432991253733369191025726567612636876813052801807001098887416978828729321167264334601465969530150983210928525029472622668893649403309693256391208002047776234738175559252302281851474047098170872333017007747214967220811085079316927360832717064 (-52295525787047268369729/13562500000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 652 47 4 :=
  .split 1 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 652 47 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3343483637779541460764324386165347827706808530602866228430359242283110839347643373783993897314740425764692205367460142584118150153830261175285200582712313406609328447760094758859108519512139365409657127667878977133180746553009953869945158367359104 (-52228030545517186385607/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3343483637779541460764324386165347827706808530602866228430359242283110839347643373783993897314740425764692205367460142584118150153830261175285200582712313406609328447760094920199534662480577858372387067104181823267727012197580710894601305729446016 (-104456061165148246021533/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3338962880275637079299255079833383502327901724666870819450382723502957460380885316094173621242834524965856042150702722968006761651340307994293120376150600733853046589324260773811679270180712396698101710297810179421563447097540872972618626833690752 (-104314829259766155718557/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338962880275637079299255079833383502327901724666870819450382723502957460380885316094173621242834524965856042150702722968006761651340307994293120376150600733853046589324260937348902967388586347242485008960457988267842045367435047070674719480590464 (-52157414546793642436197/13562500000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 652 47 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3357519287222126266835111707992580099143389624327981735723212488155219678136219531936355560293697281355566642487005325624959270834016873076020738681172669106397083266872056994011823818947631056221469048205698339863024219032674643387874892347474050 (-5244728036968509416031/1356250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352338031632327274728101593605375059725809024313189104917866316281000715625415318487381590379373626414475875973898908384054434456964648401979773623836411208193631275168916223518619628053249235421751418980876431129820175394316824821785797124657280 (-104732686802389301740779/27125000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 652 47 4 :=
  .split 0 false packedTree4 packedTree7

private theorem packedTree8OK : packedTree8.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 652 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3347832980428044854113651315080960700636069570852062051489518440390167906143587775043774185500875731066735915267519717087612410911941994068633554604610659984939858835372730963681901784334431106828782340761717861793266610454582072891104494931493128 (-209183884877279156706663/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3338756223922081285778407590132808724801732898789111050660694149353454422406162317003246558034573987018108814501539929685427037290835416000552794984501669168747680315502231171560403952519260409053885010810614539310462502201775668759475381795463437 (-41723347405167880833099/10850000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 652 47 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350398238511781240048902189566315565766579530076310555497609289454387177601441087839194004829927919475106612344767263450760610791202758416746977156501910955899950219891715494200778300198980940248470778238088456290076089783616036189080168296902922 (-209344172486106418456749/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3342989761913675209510942310083789270175387156380032213624722491875116056090371127182742303141706701343369008865086018825190964248252056580304966167596254286941949255632265498547328608300095972462962423605095185770995331004591672144520648914485514 (-104440632824223205548831/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3328766652705960172375854783338628110943398529847693136984350249981372387599472372423625825743442197228629561256678592738665637409535797956978463069627939555563867681377032484662540929718436320622397335178077600770190813345636668147770359551095050 (-207992556501011064564891/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356148306989022017722226900896579043673998814559182811614789687058150026721002634863490215576119215691993457019876368227797768956629753265156413828418790715991215482586453340310701726010831207569692376408110067080625238717697503566960225654489356 (-104851726823068957469859/27125000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 652 47 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3334246953114914575632500676707921518646485265282593210606363852802409082781707301151036962500464825572607378975081909096505309872179383331211458826685164269004351330851070631603772748563516771312991785256195264486270824126488067825565198203568400 (-20833498677217867656651/5425000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3322372704085044240021394061033676971341696125752312414555482975279763535400626220285655531196702252344326952946182365367093804395551534231913488865974773605450119043699280169877839894662383239975098021201962893145352213965601197908466526463975554 (-103796520993689004987123/27125000000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3356926016266119282447083724955574176824713195529776781274318819968837572675532125223870718694664048523307380445885322831726396782278633537233248881868335510732812359806136650156758859113261923671082622771331188089890855407008586143103288296685842 (-20975205020627102840181/5425000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 652 47 4 :=
  .split 2 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3342143418972395630620325278311572617288859093712797977709634613196756043913392364512946407271861888901188952581753242200182748647601336812847035736084096769956835655497467467626632453352900599646071509797548658206860564152371562236275034364920082 (-6525887163745756319493/1695312500000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 652 47 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 652 47 4 :=
  .split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3354477448434958519655162096426567871332715519872608199157974656067505515978477991897581389152857165719325518988817241055239252592473858239356718752152418750039993744799021741562859008808387795155366478740587812589870984338599914565745362510352514 (-20959905871832908456461/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3340499024100612501202413189447535092930035728965378372296570983475268561357249692019875344893311960560665250268830432122082999910437378651807532795807456747384845310298515743295195277439148496458774417924419877456329489879176124999086116091805825 (-104362821307672028282337/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3341162934334517057711042676776134458099644314121718582496679914476400000231189320676718343680840947796486166409657346203961491832421786544524500409010976851193735995758214050754523018588541065337684194620375825281345142926127109623832893546905872 (-10438356027061608206277/2712500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3335809847138415045698856146050210928721166897376764537196729866370553023681035312245621924941953711496697206762614125793536720187790569795791222578747824362149724306260891597086976723944233781975621724433439038679357438162770268276306774851928336 (-104216321816823587587071/27125000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3329763651098332764035169355316500986232576276851881600170976458460362053172595949982637082857752533120843074920169354212629870078007457654069781063176086948430849143846931372663576646924688891262490055655406651489201980607260986758265977766105218 (-104027426938693795379691/27125000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3315447085500831450523929334959890170013201637684279809522359224392942098451629107767797632689102303206903798080404043829973566960422644933088998637477629383780011053981703723440522389866083521934880563699315734304205043035181049544953793419231506 (-51790078148296228505703/13562500000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 652 47 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357589796265367580154433625594260907176350429306100812556570908038467483482787246687441361786444445928099013155426642486187234041582392960105393481596322060458733350984062972006411067793387263979152458013209193079895636372372198880895422060380432 (-104896766728959905304159/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3346153005447998347886778533004004190187587049519726450615977845597248772111960219228622193049556650491723323228923613711565124888510817059727061541098264288473573897527342669805045478222832248125117869963090694894158968205694505385149198347092240 (-418157823948782353092483/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231119415849063293736003766654557559230437006302255081068981607077354863651752594002583751939701489677025268391023607431220752147917517085578274261640648302519841577274746024315363149842443025231027613636651119070049680742790860632890885859483778 (-104653473831678580172729/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3052714345473538540533494684857152097923907603346031839774774230853820914870147273119920694527019111905157973408094865986933875270673784038592311461831728408459357621109096528988002130495419372416626605047660964368909711607747696820932348555378962 (-104546471764342007749337/27125000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 652 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2975369363232633075113182978474340950988108111551567251959258405462902115134001623779118429169222264469436159341230271267827459191235673740032564754275597906618092107275761253857612891618139770305202664748422083878669008979575230162277241249415442 (-104525181379472731485047/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2617906460334308930660161548243164847575430330285187953146312656929773766652410594983281940235260641030386018512670853484941371584552019703632407297885811416181506847906514183204820910813787150036231817982359386919892563133142517504682119634698514 (-2994996131457082712941/775000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree26 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 652 47 4 :=
  .split 2 false packedTree25 packedTree28

private theorem packedTree29OK : packedTree29.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 652 47 4 :=
  .split 1 false packedTree20 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 652 47 4 :=
  .split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3357034215219065812900983395805674870483821235660403898259544387625690604475559974984608957511653068884217351500007612942729179265197928060214550123690710291977782083154878948867663806381363365785524593024570739333484126052886175736605826193313920 (-52439702315337105344367/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336593182552690058618408432255455095659500072694690948280244751183608630843629360058092953988276040428565517023165605821661229459660799332271529191565274245908932109418342899374702643022202009114836831805982932256961299039910294146113425844457601 (-13030099239174686250213/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311340031408011183058934480469175269857926234310021388865139230338567832373842648116492999489594780568974336723556389901170368572789175544891841854326189310409500596148669436865546003372117528160689301515432038844408689807900591704378210394501395 (-8276147328957860865549/2170000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3324109904173328583598925914423275406125702726285172011638532245766796671573065305160600062448986536187127631822620521391470806298408590358356818843401551351853579263480344911154626085324599094565462017702442866702531102612026548954158364470100243 (-3245337371157386670729/847656250000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3330995723046395145259252942355561135158941150342838566332414702231568970771030168956739702594746560185830451930976213930245918483446032105596701221274735039908237565867757678939228281439498010176323719481729838301960470292426749416332931295953175 (-26016479666757268885389/6781250000000000000000:ℚ) true)

private theorem packedTree32OK : packedTree32.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 652 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3349729822158747404820907332912088007331408895168523454273336285247932899560126222806588362461589039189612925441732727477586818384837619832138041822112597413178275605424700129229663815296728438987943465143755172599960686621351777876598576071643411 (-104651203540147878862887/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3069292227512521455430775681702032185503754545651551075862063376307274596266703944365174569908039865708396661612497179022663839697395593990740927889036984710412256051923317806188406275950483436187555160818645817400114321771833928251070581370073219 (-14887486500494584021769/3875000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3206688957031971845341015355965366229344374426967698352324155005618800501281251474383356905384577774778266705799927780379704377058517399875155565308029579210908312545920785147591312751974195751280289276222749521705833311205185787528605641115779357 (-3361116510069722445243/875000000000000000000:ℚ) true)

private theorem packedTree35OK : packedTree35.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 652 47 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2291889001858847884030102624493105679691651527912992742785748798638314066925776791596193324855446329580973480472418487187865660655534938909897633474259320492928648152348189408364610104265819648071216486140511221958035691330108577422483545904415006 (-2619837369777224518123/678125000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2867605367993695135414061377291766852768283406613332618436226519257704250496807120506264337410447091735952298110676170595960427800534801843466427449082009914173847008443632259257228911348273043126822810822141799938289129452578367074505026651607169 (-103897996707919244790709/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2479248929101485460453936765532844837534686688173751196664020415984500646875192835679068615670627570039186005160645604495634570929102781815898947051677293822691599546228085173046145347334892964754173475693124333886889349540889526743064871212830849 (-418754285829815497011411/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2343658111475295401888302613100970714528007516411676120137500692731218723907649307862090982316703598914621826895296145745205247469395984382037712627949202533223986173016007521637866836662242986744726205510369600726110372010609909349391759820984606 (-102782824302837870551433/27125000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 652 47 4 :=
  .split 0 false packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 652 47 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2764423106125017319286598839160901063490020444941068935660596143925368126794092731127424798846240301129880485483483330681366597184474429991653403965447786387622334113094340938404329263101165199693126440141113477287327383550755447065938569441132823 (-52449379888227950022567/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2312383743297726303012669123551898441891233623091284739359929763274598944990864324417168881647338289665774590779136598654595278845760728123631803433768062649130078278855492619751077815197877619569935525071650165669259869150547338337479713198784791 (-414438430372074605764611/108500000000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 652 47 4 :=
  .split 2 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree34 packedTree39

private theorem packedTree40OK : packedTree40.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 652 47 4 :=
  .split 2 false packedTree33 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 652 47 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3355798288325158923314735834217647748113039795777399903397211383140467434705990667930345405308631104807872654406585633265128406991356588087788205145992256368124099424015461024696607740846086224028063368815173715907905195626114772898940196542038293 (-26210198378436966407301/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336427133365152268191343804045754140569956061693300409451846579317761340520208362344585853188655384388673751292960290565711981260067287513572627854934268533505413371816102042864155566453316604961588693909014482292675800124818754227304697600229668 (-13029450663957685144539/3390625000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 652 47 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3326020576824594245111373123508319185464253791655208929285801340131014332687033719851966938489858936794468138677598363704706539075459074966688971159615386395653305252298090917091898180353908951894450319194177814249936105597073819070450233453072513 (-103910487822084914138289/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2029499273870878202386058379372858316755413372534820023413944115913477496764931477810708237321171817662252944923833549481280377277735547107605466182738069671051050315199977523403779659303598263308985044209493295179203769080076797211535561594323222 (-208902906011580939928281/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3128645317950702942459472035873655615196382899522223349103879364401981196193099539206074167900919342058299526252315883314493231037560080159209140487412889108995220592021273068638843611099739399115565200505891094408929952680907194305105851966636316 (-103399542335269185385743/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2645924102540838604881109152004623058051897914791188278304913789205456654073775089300084009481790742724200404221824938779093432438035131802703637599265973952978621635587072398235256047751131370985377523770224329929846194450588164007894305720819990 (-207985446843856143575189/54250000000000000000000:ℚ) true)))

private theorem packedTree43OK : packedTree43.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 652 47 4 :=
  .split 0 false packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 652 47 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3062578136058033331635332211086762268159868810909414922125622167768681667573081010031605500584585147422145554400981232155014783443426416852613351820533440277796328556862297965361132537451209432203106644696294256105282834771313751283840914728636544 (-10463097229298692399017/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2688605359658555224757796204308749603309330816380198863877242725745634974100502295335367537464323585303723047068326962964517207534840294272629025597267946964903583286461097657476600114754549327876134242716951611172305127840716991042264904767692929 (-52423460848025777004833/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2852657502920374702289005761368582516993805549037539684153220316927316732527437989897582280258246727568970638964366231329855718860678642133537978947583053954703280656313435057800216208888012182327061005789484635753982641218354443682186926269743391 (-747082893207447311377/193750000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 652 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2962923931044565473779832615248707928916514754586267986933687067532741818920334235210433190354333122299674272685994872244985668265694665068088063844820619539365880349580356877362691200161137508515450041350286679214943046938163288461492538329874729 (-209790602236807492737701/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2561725938231884012381032877989931889076709164492250458926835500523979765708029496073536341928742028051659185806941376369197822705994717870315231285437341089174227934328570792903552414183987612911941652059639661184527037976256831257118570845982851 (-416430451806996504439377/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1186401233255521163311768829901038853054113064201146603008553346385289623092468134178549983468511697114051786929764753473640975728611802508684300033958462736288252841173706739808935722149419014344363259413531057439961937882148787755955442260201767 (-59417179693639151283527/15500000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 652 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2862541792439863948612806913167015305652268124874659379031472183625058901162247674349025380601107041851915033123356343486267188409373681853828130232745643295760275114737130391556587636410885934017324113551467994457110201226553884528784377352130848 (-207675538480906240199947/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2795263402191165284342304980905840270227767914361398302447558741331946785215100047737216925399377936695495237649093275732563121204331015411969119466922971040199405262361355135594389795239138302598128502409733550138951918056982010842533901646545025 (-2609128728048972918913/678125000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 652 47 4 :=
  .split 2 false packedTree44 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 3215217764242527314032325499682646669856577665215230920865701161202967514129639164146077945950027022838153761758330658694872251559630011537663056618416958144059955304591981698650136410139869058557118903706291229509782763734355961313526313967239453 (-4194023445312874121083/1085000000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 652 47 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334214498638417054167957455341766916138395752262653360420312048720582083466533823675962590605824306593054664030280360633731989593186973450242129784122835078248631246109093997611509301839407697896461944758551619746066648659930172101983984201244801 (-208332956473589447109581/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1297160286992872383943383518167669684526217308312145399867402866652926439020174377898374251855202558140389452086012331067051932357498154721370714249117800798546734467606565559933582883925276148301343665987203152708308872752790398600157999074832670 (-104640369613183238273849/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2980868287197523758723801343048651114902840907729201089540903357873622973389448764079908822674699566712309721106621202892320747435240048284344414810729507852330395566014615080480147089934154032095981352500355619407422726294062976117528236087394433 (-208099104988294513058819/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1418286722685987761745127901518034672514376657578455193373158395103507394658011048645848111009254738986920492871063576642545630621154260221259743328769935693562548303290955933753163415632669690386822025345981642271577115866947702986699991674724638 (-41778934203171020298357/10850000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 652 47 4 :=
  .split 0 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 652 47 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2565762300952943418135447989508330635446506798559985553483311530316111999197163953977805237771809641966924223909960565411831419300244621580134119140873418052228703586324084516708418294668724318605489218006471262112386895733972618202651709298770219 (-208547236508194070745669/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2159843588344166431128887478226428046629791172712985634448238498723277544311738908755229032473453765434074225174065270498489615631470135253391416483123715603423930563691609950007016730312137758890679742505323832082690924574007625549673004072112427 (-104512464727906765701519/27125000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1911827025935582300164679186277263727275523097949282114193725837660994699592014877046694832679546078051394815265720183954180192956976990703555141466832019657492610911573086353913033332505348894110057604974341328677586779078516265647844398361186604 (-104547925663991052882029/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1048277377599710098700103234206812441389940186847857195203234803946143726445759843893179042594424560252156365356901196064085551369282090573595030550363393814259516285536295365414844405890786015980697613423653685975279872619818754387638648288157996 (-103847789948937980289469/27125000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 652 47 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2404828235846436722886391013885075554109911960271100624327699554571285162989504013374154824583786049424363761466793077603421138217549891403246008416507414830977130557023533249134446919129101807402811875514193761083210326404626233158383582258217259 (-209789053494954779686243/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2122943682068275503740597507145317690407132275371527806562400002196696356957073502501883448975016292163266425959306786218712527127432325669962781021664714224276220732535259146199886031049134260833450481141241081318571374696301453623235063467761964 (-14939981536985830346327/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1220119611051261357152075614941672160440812706450412541954486011169408399202792686552474111200947647270907183800968391679692790574327844231364841431268076621703822643483110280193779636568573874675457753311856855646074389806221492286597733684683052 (-103978228638707582547189/27125000000000000000000:ℚ) true)))

private theorem packedTree55OK : packedTree55.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 652 47 4 :=
  .split 2 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 652 47 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2485437679997002053596958453908757392451079264177685643841473234671352507013671336331264280938304134568528638679655631861106216684196933249968732680096848377370119086938875672995790076090873738201559017083182832527730841612667324601225906162581803 (-26137584117996622736523/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2314546836760979647747507545112398115891361860486571125305643444428806800987147313565423287913928730005849394952437583032981894688883267173494721417280303416673662824402327384379782075477974510366039907938879924175809723660712396801384764364112173 (-104831978101850116318463/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2318835307730851221563862801290935045682586818390185547471711710960254174841622338112731308403958729947568895595738098963727323878872641591391857364071971553961038121800589727249335511034356515639570285254108358261627525051213550769069100533891362 (-104027005284781440365501/27125000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 652 47 4 :=
  .leaf (decodeClippedLeaf 16 899936066125147872981341704939186173543602465308971550123389983648315685857906621110848711416145666331750331388690202020976448177352506453646576936493653533403542622353200534890902194757322241051557309249162021380858364077438754774730638603854115 (-29968163398563765795183/7750000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 652 47 4 :=
  .split 2 false packedTree53 packedTree60

private theorem packedTree61OK : packedTree61.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree50 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 652 47 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3182125476536331607518191253466762295279229308199083227171152829372927214695209862194503215457578913673113782067653716819558869203751705222467849447880372006838650103369160946195412370762198450764874091641174613665768399731131556244197660011348251 (-25854533532090501900223/6781250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3014416812953744450155703010885515510279423191754759818706431830144289856244536482839694143790869448474572830570022477429407289086173946696635955370912719738960250670905779764311727022745228325853036049197237815963415946438985550724141310500225316 (-296802371118332908097/77500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1319473390758210009013274320372689102845935705675536973762350499363581093800348975652761562695668392854413525002337120322554224855389016115007675252667023831609662607560649181399162560472966337914614303593735648714489688117588595807571020773396758 (-8361610387523284799889/2170000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2170953932970569351699370959925661686640089924939855945459414796804372229810465680962484156538519709620221258497966009640387888317542870377275173197959862836288692843176919266695192986911651236259339242653792279836714436967186263557856910939590786 (-2980310599141086850123/775000000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 652 47 4 :=
  .split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2773828861421221899335933485399852743980166993040171239300039129989170609852547446811347458888378050290806782635969499249982499073225382632154592618697539206728386118971450915363735456027137421449072026911445521747081581347717795833587747508273442 (-4179994361567090645337/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2136793095951504539747316904585188077277404542087168646496697872366245620303923012496850891169558546361061540585634287825042900200920969825828038549933519569939884837468264016520777393951000974116006851740538734099955777701178168916025993811280163 (-51854637526047467367057/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2235713402626453371114825628472342374650213941735685841750904288677886968183072555365474639913567495199328448964533154845946781296529817663362079126985249079128951080635131124845302861968919744518257747708534180528214681874492353630495620588716311 (-2057867644038189529059/542500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2029629768997084048368893318654360732649744440440790023033295737694873739456742561826987601488276532522134113153322573256098751731043922992540899710845097490185570450305124578819844132826705299119394566383794227619579766846258207836765772715475223 (-3247635137114333871807/847656250000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 652 47 4 :=
  .split 0 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 652 47 4 :=
  .split 1 true packedTree62 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 652 47 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2311762081186516780999203018525247353287415159324291676791903905146273857484992640685374544881579810221596070418650984481967029703887831112114619975942511541842618797607386956057954146271655743489311059330288520447375653237478784353117312943210771 (-52434793041253463459757/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2075525790479390038854166806214556540629800605479395993173127133238667569708980192266407874548237076342754512920483157542479244587401756932469661528873852955919643678458125438894755095933631868241035969767087720353455837317963967229758418962956418 (-167452850887666968709/43750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902306247390410516482370613453857533041363799406317433411573317528122913223299158797947910995049006881216245678409662130475442325307212604846100992519968412270430121099441386974818060070730828532994926652215620465394753056825203331364470076555543 (-26091975948885371940441/6781250000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 652 47 4 :=
  .split 2 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 652 47 4 :=
  .split 1 false packedTree41 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 652 47 4 :=
  .split 0 false packedTree30 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree69OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree70 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree70OK

private theorem numeric310Positive0TailsG2S2Grouped4Support16Direct (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (63/20:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^127 * (100000000:ℕ)^87 ≤
            (directSupportUpper j i)^87 * (100000000:ℕ)^127 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^87) (h.1 i).2
        convert H using 1
        rw [show (127:ℕ)=40+87 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (127/40:ℝ)) (m := 127) (n := 87) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Positive0TailsG2S2Grouped4Support16Direct (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((256391473/108500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((74512619/65100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1246134953621/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)=(1246134953621/1000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(1417317224177/1000000000000 : ℝ) := by
    change (1:ℝ)+(((246134953621/1000000000000:ℚ):ℚ):ℝ)+(((42795567639/250000000000:ℚ):ℚ):ℝ)=(1417317224177/1000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (63/20 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1246134953621/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(63/20:ℚ)) ⟨1246134953621, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1417317224177/1000000000000:ℚ)) (y:=(3:ℚ)) (p:=(63/20:ℚ)) ⟨1417317224177, 1000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0TailsG2S2Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

theorem solution (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*pair X 2 2≤pair X 2 0) : False :=
  HlawkaSchatten.MiddlePrimal.physical310Positive0TailsG2S2Grouped4Support16Direct p K hL hU X ordered failure cut hEscape

#print axioms solution
