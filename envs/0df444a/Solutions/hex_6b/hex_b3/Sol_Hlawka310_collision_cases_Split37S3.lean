-- Prove2me | solution 1 for Hlawka310.collision_cases_Split37S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:18:32.456289+00:00
-- url     : https://prove2.me/submissions/5f6aeea4-d881-4c5f-9459-60d6c84f05e7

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
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

private theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

private theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h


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

private theorem supportGridValid310SharedP63D20N128 : supportGrid310SharedP63D20N128.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords : Array ℕ := #[143712602855987528096381615557113291458186818481130149954348659859425477262579044728679164721607176256166352000908687859892823529831594022803749085352564908266547942959721095038803217530333322685093682018637180319347402984277749992032324571312413232168030869218366929015148191731294877267248504574694687656916724538535361147741226270258980071535189326211631874376410407390342382822471009137710392615953527912765134,
  632567377136923152292582518202447125727159123773971168158840449069406519081354363173805441498437597084145329129770328890719283287482569630837702973352482799569993591891404640650198841774984334561527025865183514879004278741862465458968132449362126855093151837579536361388412474618207296123932608303205893588702204272135369297192997179079998975815858181266602061607800698355716937658573610772094189003300396458452188,
  620608968725269304969551310414424788538241837702176019718914124062759220894742917904198960076358764957164483712090454227035976063304808980719654336377595715197816776892917394290271777616614419340618858923606945733498948146853541132927550065593474786948040368194664923971086078295656537435103261608936493740280974961335351931553980844702876936474596660451102318999833674480017533324910753522677457752131241797073976,
  60217518950339196376008029052352866311392136467269407475073655238816859039821856947511417858347126796961422012682842944798981220747457130768687676047625035023145993978974752516441349568775398980431499278050798651244067739273672809989485920838052845568407247581566128010028639740054778030383891786466214747583855623644927470487887468873800442597276897097255018070955172848437190971616151545596091055776733579181322,
  688851500193984207510664818116902482383336126338374068024748533199309100841554206370050883938116007356407478993143150135392964378801647434934438471408144896677470643966047989943550876327272035323536925657225528194497315977979035258857896589120352978880046429588922251287743494273473033672816363702427989541577744688830327136524183624899704981959977063170092745357683153136630432046524918647883121209468897932589322,
  738194533405438371999919567251455397089172161887365589082810955590420112537242226755961691277110899908408052960270210262030122324633673517001928369533406440223927659414537043122557045149231967913260153479302403315840836490579021226542390727455907948457676417741242917244294201661502799965550019680236941579005884982852240435417968736998155422924797846059232584638618032868661919554411826241101419324541250469614278,
  99168433094654931654452165038209648132670619524723681299600697724351672125789140192879608018122224126844330545114725920624117463800296343982538403564277298632495382830824731825164078834399902429458199706959121640076488919225749975031664973173545336265756975975479843380050322621567218022359640966058787655721997824432592480353992563573266906616228377688455056825128828389385034126565043726895755987251711979576217,
  614435407149827311336990960047038391527973754079425667102158106564368048828645372335243027146115387265265617173992892179704419331710340669576229834698431381766340776201261084923377833897208255518001643166697356551841512421744714498833131605231204307074173831002446378000107003043692410577040867817688631847818114919336956668160333493971463802726805237446382440548488203506136792207363570405711674656013588866782730,
  652183385509347047055924000065435500664970345833744574903127711185850356657314927225520470091682197063803726897027251099566031122039701583027101419873848789017540308938150260198203871119454387100762350562317781755200014359262911674639658513129949068505936869561481232039858340277150130342363668760188821994407207967208159788363401439843224221749368144332259430226353934294992462679701528349076098211024003229387680,
  36961297773727815596274369413240815008471597840970620547738085683244833712776318167726014968370045781317956624632007016981049700908694715814130938069295542122026337681717157616560625297182849198723882842216156536777242877848517047357204793055269460607758199796436719209976547100114524639804306786608964413874937963811761697415066054870782438104526581906726617944304325691749657038960664522289030542129866201236170,
  64126774675546003824195188960476302088716625932920421178565927569285014342850325563057471126419085341003858279367435057777550156935590632781860263593649092757330105061311580724716998811778424470482580219457678302247129221300133133695422923011903295782153395935691943736420046682583434650087637161757300420933354045417212208178849257169840401044939778001907173686850152713952077209461640667644085426106707903435699,
  615426991231176927817805976557890233808529564095949123024541214950728275567207881924874583290107660858400797206796340868336442073830481820654112212380877064914839755183915974699572635943456007129498376196896268229587038216186461927939930548019239037895828449497735533081056364676626659459624143881004875688997840021924823051279708763955687166816656714151400531775824114787104753053962254127394014823487123768579791,
  684993546002520410586146379707811186818952188045783210024729250942395826653021229402750529423303008191100375266588453932494417663371320826230950678573809972798655817509285104536190953731470827702482881266382520513091760039959036526878106152907389088119413603027953238602303768586115290017659636474054455252682017950849891607059744419529946187711545407367954027209876233903505890046538984196640113271034144760714808,
  688043473584816443188425084481980075323734029812073100687586840526605738074487744052245114393357923687000380250528235082043142052252539285216408777767551278945599513625708287266096513587506385104632590923188737545440407781195174683261036664298806852745796501735027459161798183540337481086086037668708894940636575771805023264396421156688312683828515371698292122869294506432157975815843445370206965941735331141469706,
  316606321219258213822260240106861851454058143878563022888911330770795062943970774365543578649069973397059230024260125249723142713384406743608139744697733760243974642755219688571776642885297592033155301347951923405662913152369560940989373309721526236494891130217190720679284354980119370286550427395772103316674976078241793673786132835196085938408345780953404667720511789065598805767105218735442841345718536179827564,
  770677520504096573420125845936597773925627134511836936658504082471784960672115241316038502544474007103587367664310508692841508036821903784370260680857395963907272045857130797377681779513309638658018990033963266008517893514534378142359127962802746203960188974481910220992246582086119000417587026173391100360542156420415942244281268178523961826176362680363758026225653863219015952604427090601516827021971510348287363,
  770998912903924964268225565746602319457937608775550929370036482908900678119736858497720287483500020973151994057607707774083524995904163906908162439411638627325388316662961215025543416330589381018077462519564383003831811750989560850022156899021244611147106481356929857665174502677312256394881745876473516056603902660260209286684056145523415649961695214523031004796743375811555233168261702553182894341925868774546026,
  86348479782140935873916686758986198435803919505650282643676344076769476048952115350854589829951514935513063149724920931996040851130414561192558854749994914478124326185874500316100489568894731279752660456399623668190129899046607266064255366110705745021592037291244422471994375384126908327429735007813001130565751231222298399693889836145477964076697992776336883374947216684695527205933546315926644769657420147137573,
  45112247220686598952967346125723261339590273776920732328192521339384629411757463790985125643615836386392816429486612448624426850681801976643222571405128454972391327940365403208058763350594147938325260416095046616928702347609122391745919908135882113549438400169776535688394451668178837386502133988593875978071764789818788598555655338631683997575524289713715998691476358468542183573624714277647636087456886310758203,
  613902012084457781757865569791781866093456521289698173093810480101006960403674373601026788889732119133449209232401131519751566209799879432376820440543174428421910952024985928836692284794791196379293340839688705111809336759004913473735635109835661429900637813166849434808892460227072943358112365280738526367060023355418194034054462366999954797043132332040312477206668920924905528442905819304931373502063705612968559,
  94935611875390964645682710071830287979661911946561879085165124991526933062258061670492181770503129105090105257701986865696313887741641546521889063511030844703031741092788806519522149857029460177341508548078997752030394805802871947844244400573967849323619854176774123683156909949068893055993302853169122963524466518535337048470319751996822298989679345743014080842215196009927838096642555575621118484005392472460125,
  78097902689840167155440605071501061101217985534399569829493561651615100500869315947909199062268115846847114718076000435897299028727274516568332291675814347185362226365730325695207374991880171986536609662652002231558812212352767829749190077853643124587763652519901589574127935519243230285408594380273629788626908450896261670839007421866910875420600250831295551977419555279488385439571551537421936792426511457624487,
  107173554938650853764221169228951519653724118662255461778359865233488796167923207374083402934073710594142109608789512988410277738403692693483589774150653435646269061639654105790128511182521750724323646351515388133477855893000164295712246001129796263544649546252052459986663548076027676119124140975366928858842804074759643103676991939113509757725272424436046751276333998944084434184360314852573497532922528948422073,
  736321824349816385895483379432241713163763019960017913272009626976693329427882788250598871120640721664420071364859565377436608692967206328192707640482233365848328191774550116991483270599171229161127108469921111264641162145073388559125307057060821231660384767563581548146587435730202612067951778987990421565643739879802593202885113303378296841267193570899483108286111320975945027592175976693131084573921234413858309,
  655799725164125171672141658083272572532837295786401953024719686788722031000000641401047008385182874324762665493436723744438380218561353533420804596769509014397412353108569270720861797999058521030096450534385405103963460009583507317124671088021604869268054514611555461666015160775884319815011465451096051669899347256288673260562507017257531757814720451048528166693632156880317175443452080422987345160405859487606352,
  158213661039775160789268323564970810854630361024902960803247862902474704779549986230543860720223973549276777358234012766756532831603927937534477822203283899633418180897285985768809462530330545574232748659540380300615101204518495976835337846934224110179442152050899114734854267633982964414745869382820613418960527848483563811479413346545101941733306660103926524966052041935133552763111215465308713512376422828414538,
  764585897581938690637573562890481444291540043842073101847421230607431104163602274059708038339253620890225188359878233169774965264688750561661333552456868106801002666641777210978580938003315727516661101134260230185156948710796010592715195953560897849704348567139034236491246674099932722303965206615538972294783955812249160666959789222004229840884868914880352123170486646948568769907822895151938433043216934641012481,
  97760948426154705801801577791715172296374755189443718937796729111396476239479568832027652834917614967445972434824859888294157950698785958835532569505311486166013375484594927163423838041925837255598562237630638147657552814125474630850841424909765831387558685316369590076664577063072194382959691269960505132007422911068003138453848727814453266340572175661351845071896269453431284645922378976470351464977383785188866,
  628337541296324255427943001091742780275825397891350689045616338711327783001467107758831753668385273308289009355824735264318262360614362182948460857203849218932753591903268846315308785641037893200648270085107909212633480741428200945425138860591242140039762582789995167244653992177056697218407180894405457508598295951896304527189065850725839423139190524539241488413593432931720494039829602027552271234734026129115694,
  675969506957985116290725855233063021895092691000082006182194893209532701372264081865668673715938835178873799195892937723497869541956838769435854344350842814112660865272613998803299561914016285676180457740812757783044370578314231088642393106532108245730922739702532745423818779257926936898352508613193271162532386601298105929953452147764970356182681686268378756810716041207270520818117657627085809915162134118977345,
  29163319368008986600642844441897794384988353040817855403463642932710183215738009957228251044986858359060074020681793787806035818083852687508496930158382073687940887558265189307451035265379947656318032129525411578102693314657866732215924700915758390794964558833588967954722066654707311436388604181805829681550766809958140907315024946853909807722940293745824317423241282218711356862601194231290351952171476805454208,
  421029451198181383409188848401072770321279720411267334338991683784672478098713123484116640093694727770002420476460906132052142222221011611287124684970834439966610794763536851796271770147511365848246893948379883844224218309656568749903653860250212237297657082259415563887403797917617820016339796463726328965386977114816206794799013394170308165725887986637288447055485686025251997505824473452229889754161436973294910,
  93703828233329812112427416722749696789739460231001164121067522186373154712044334286615066211091663935513105322399299901606653834050722771689553562744934041]

private def model : ClippedChartReplay 128 518 37 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4741950608111/5000000000000:ℚ),(557957149243/2500000000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(45851391617/100000000000:ℚ),(135104415693/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(310413186127/1250000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(202512974009/500000000000:ℚ),(-1342332545279/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6121899295891/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 856700139603727392579085767678534736654972027721436503128297852423887232444265327500306815393196588570088727443792266799842623032242099159878350875367711199619752363489143276849876626737812391786974438976163675132777222604507304161187203455688960 (-2949285008727845938713/775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1927565493517031800634233190409004109090831212385460707984879092660167796975518681506017008923014079084483034547327821489855878318687688182619580399362412754574546150607137585512840579679646198929082470030409701457772278411290757988377892975599874 (-58470628526138886918819/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 944073692372511866242382389972863615982578317795920760957385865287863597823138487609485594766373517771490266018081654484901245646836038245759413295537249910567873660434405513159540994 (-5912547405662956174011/1550000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 456505969479439804493174330388761464354670945266447599683394309468330736143366925690116507344198073993766007923920034561506182301190201356700298092214089679105050320078404455131720356777990177218173341176691609474977593560354511715618498160382208 (-29407073843395813236477/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 708771151052886030840256344837733285568179420398925378615036596788661540065489733115425662421351224170767710351958323865350086736357196876117781560640857209729956750699746902843876609456248528851773853972092160231928753272047019223124940845240579 (-5830713662037680891523/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2331481913682055747130284300068922979265428386361646103161811871501418189527100095327015412550621091240338803691818270771284504574866547209382392022371025014435205939485357128390926594 (-29495455657906232679747/7750000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 1796940337989020481197643163373372311990212664301557246422012116623156142464208350864938017563597192576196277156954080273758046277669003459340277510379629789524063648007477920463868161 (-2947486397926122615549/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 598178172550004090244906667931363608152995283314754096385870391407324733610028105479394732475200477535299361835505863796871341461962117599102443451946051499564754538880444692708222883836002612641795037709111355868324285717991867913773688582299778 (-14785240442895949264359/3875000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3099355543615650550329026357432911666108711020256138749746417448743064539832604421210263916510804114588468821331196707614039490797143383009499016735995104886230441860446290634289238980270224007418043426159962664560317467932523376544488327965433985 (-57778507680566475864261/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2674326588158484336108046184269608126300968050934987504438449626130975978664979868206537119043137218427954556348968075598899980672975364542319126832161385543515852661792980089471767754521605904587468015954542387862681573879847210601357140673712387 (-59157592758636437958639/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227234411846243976035866951416331279999737841831170975641071219989060768128023512135309392080819520194218147219530304989649495668893321451873201740256690582193264588313937383951407509400165319130470093667435757423064528513204369669239394161860737 (-29221625997448081285797/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2689503874603386297297160953899386935734010718699519700064158533724796337277528248894688735301648003261867837410204888222411654964222568760671665881187888669761239348268598224107645601711200702911175282040596613221511714105941655771928935561805954 (-11833243547903869180749/3100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2247679675464883864879156734023175641196805858475966860664397862034770207591106353715729237859600167407895223794823701571296137017986197483190011146437851800833022522826038446999291486653955702554665677843498059980227165706603629951286780174921857 (-58017465183698943772599/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182737367700104635222331941813051264276103127197148355539232193793220204622060597688401625356828615924218453858645146539538625329803373211485801638174107525634588173180308397222538776054351800882324135802793582529019686564801000671643566527234306 (-29579472956128716268959/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3040056813123255780668496813978878115036068996488642808839543101825197674209518142215160774370690057547134868069654285118660658875619924360699401756649529160995111059488627897928683822129930091280261813506932177438962798191547909010935451364348033 (-58903849575038919166743/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 457491350940418069902946940976189921498164843071927348343900918716104056467720242142076380452117676239267504880141111218436374682597786665879645829545577858986161185648026351681614799074650584337518183965046747781510232025974967745985069201416322 (-14664594897195134962377/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2401162547005824411022479001197354353823200546483651645938974643828482793722191958971418053663847249398361913884474226311594392109618265228216959356604158549426253597577062337339920250892432238726623707560026616400530135157520096528397660532535426 (-7296143032641760633881/1937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1913367623785822822590192858628181697232150365939138066233059680249187329906109792919873350309934764255861781144861703475861645416202460631761191469384773612079933946560341272808108651279256053094478867223914345568085864451549635867128457270415625 (-953405257406720353323/250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3169192237417408155429394470659880095653997183781830317724048031902834777424745383616032098838732236774794414894070706186510622242162274340319915828049673771616764253439777122593282399782862653616513046206559111548945856353910208820861080531738752 (-28819237070804535186201/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2772064077632607516273058574651904509988500387305681304712590499236315084767925620791438343381731617938749255410241860090278941727365638456205959113647351526633571087660422171443621054540883821691894790403928689990770886339461363740225950339059976 (-739221672681233973351/193750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254459524071721919042152777315415526048306858794164285701878252035599982823756806016327716300219803522307980040212229114020960570224987908302003398220714769623526670488611400208559735730159674886062679791005073500444361920823778400949654765719818 (-14597541492937643139723/3875000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2574967052079701057155101361148469437032877403555954188525541951012766292060076495398627834887871278954601491951897911433102481878424556131635007510850979793233199249644962170781583709686875068171620363579224354985049231126630685339710611873423488 (-28975398104984721748467/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1163478891765241571225003299349486523110133224974717931762270100638775016203827947315123998109547687135977930182367445823988472786613567789608787967589656597796062764993583325190729649431955778136695516096049770280398780169606560613765907720831240 (-59145837454458472995201/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2402209946210413861147066551229699900064320049932473387846534325740698473571800859520518725421212109810404620661666241809711347519851914094877552216142787983942370834980571758437699794183664624787454933516326496842110316507538317388924510242758922 (-7340718901549359745251/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1705400979346312132349591277038147429512534624862704747474552654977756873825893072943873571324510108742171696124122667810240084329765794448277007117783223742127478562946962409135518986125432982706424100065799938231647292748081418956742349463347330 (-59155908989802108292881/15500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3008508561462242480373606511008205720182642132588028666081355347630743553401122826875540646483946511129773794641449169895400511204645444560450285586051920854230255805637122839064022542930335529144191372658576680424418810126979152754758480411775245 (-1473524400170305976613/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1628046750444766799539694595094740056454163535155689093449185164158998279426390387270954761379506099652890312514176302134744080134942301819021084664008874595390462761786878391449365495201486557828267066680318493103402005710522801022314494453895437 (-29327549025067138763217/7750000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 171263393214107726311562534662700619827208687631454643385447386901502360041194323473383596475853863527163264868698516026044225039788622813082257440090365878443991409726908799173448898646947533368364673389439141154798937123708970265401679177986178 (-59080503672580835561241/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 111399418263869601547081514611223086375966607854476263102113718717258498376689708718951928483090298226723804452049531808237907297246900349396696407716863874905824900402717703680087949697887171920074617107385831341469386565700765068893082787602560 (-29575047261350708492313/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2954660463923962202201209265064539086473977876661387124540800712651056959546473959871336766098218960461284132314822654557090354854921997882433439783872255787732961723919349482308581509972334243796420408727124992898210779458227109623750494748430604 (-14790380646361574969463/3875000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 163706683529527000672008307204029780112177476639933134653741958256894309406309470234087052962566265682090344384854960973816377380025120901936847333855446833314022245168715290833901848406944394686256402458655432319944350648947077099508988113342728 (-29430623250074841675849/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1403994823532502462101306447970198155513731679703378783964432636254515183549855762676542348492357995285415106286303166660663122969318103002836960455440076924810518448151185646386173236701372561556221677992043541296674231853539889706552309672595720 (-59121752484481539347103/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 395220483249223528470170471890791614810174613912913080693647420547975809476675937516099445479973180195292437274884235919634620091284412606750606398120969461981005357062741461434096918887102534791466774032060194755603488716187226532045076133605640 (-2945689390027446178197/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1184725816488466023766594706554729704436240351585079848772241569040885905629009307967206936496803273493268782814106232747354584135859142871695351954160975301246868941448025630300803204234027069670921780204252765499504289030840006319258442254192908 (-11798051752362373579791/3100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 643476130440929962141135388483256983008061165166043240399624295855542546943290228774193649489499878545292464325048508382858686746242557463035607551168338213868516031335368649591644962059502641018744312920549477367638294467185969229701601504739592 (-59036800691496339753741/15500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2976264830686492276027296967558680524444584464932025680742751706807689064811318917900310242862231534885192237534160450590386349535218359161044896671300875107278379334774186147837337907587046275382436139266820978459482267160099664361805055720444170 (-59165247615405637343187/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2130698194318267787569023524327042152225661405109464093928683349405785553722821551586315427695416752201016283132850182751963263284274478933555953061450527130510604463654728417400922378 (-3693322644171696860391/968750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1365071148829301476844645776618325164529707263084432314756920260377572550778474589868143953103314321525169998527033200093078013387150083097152397628876335520105772174829883098313178381328894580415420678546047201063408456201894908095821658307457290 (-59153545923742551231219/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 4312283844008059071947725977822260220706762824083070394934095707673800473269713892106068073575331399131858332487813778190922860082754399780903660713910390598484425123214176938597474570 (-11716106470875704297679/3100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 676937425023964554249497222325653835160966634425834137689951737618517216573090493067889208341045078877324401771056520708966178501292742964586847826129465976514339888961585808799732431890107755982550591036905859647113068047097537561588242967957633 (-11813614425272442978957/3100000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1285073338721364994323732831457286873088581917904747740701776059659513651821423624672354145289843226771250920537880806733798096715105374907007222945519187427726236869919454069748866002302544000177911751889580948290717300296543776860116449113952534 (-14783249572459073742207/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1210535512415908100873358107726246465003448236662897668509860117209068370848827820108754222421363080003171021833911649605901108457245867795225705356626706106480671333104023676232088706289133689485968003424998486093344213175442523830203696059797782 (-5913704258961484918593/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1768806138805174315966111991233701071420812546207269180506276624796552909041106849767514051662891073285316880744729626914944322845940624821446424603495083663762865806837053114731879547696158745750023811629704474475808352066079106255651865364955265 (-29566657942943211563757/7750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 710768169281670751384347031091044592987900054955606066618571920866945290019137181344893270895623954893851873273259367167846153285443626030450291877551148559529540345879364472935619572617408635526632655575121909278004922208289605383353757338194203 (-3671176993002688370931/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1788631708530008584087506191366274232232052595323539190349308661645544147624400984405256180871192832971272941661794738571239247794434532168858331581815742431120678386433288231682625305387082769870014760139986988426836820063534462268902328283078940 (-1466371501442404207473/387500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2307247835415457054436583421375162799694793642229349437199078127907416070556222405741478398092971941846103232768644261282459767773416758156330846808734433278773849976234236667382204460640302567897048947787799655567036011009982592536312590568542491 (-58615524780645986429817/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 566880205852605886669524947699073533876320994952165106926273386262268128098411144028281529831688409447072386114622845735545704830111672033598394141160360894289797598771716339898782564601662103041936096752352736313501339933579194535627522201637149 (-14718361306389880962507/3875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1777937567820101172123827780675752129409586712641628080282827225410358485151957905196285093837808860573848539746536019800673229766227716314948640321881287918499831293077449883877164027192937006261798783781822228071784886069393676322147659249594498 (-739083492281947846893/193750000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1441187601504811470772988999778886852058516859363429437857311375023051456557197057132231964444426769997348920561242985524702982752000564862535719499748282505283743094398061658479862387063406440274746984981750972710107485651976798701690604598485270 (-7342604305081834089627/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1065613668139638665302237246867039571466370511495129101755646150975210242074531914482155685794315971039151923449912360686493523759425364211989425770841301382411112129207945470445285409661342325356565331958711752879581770689373692505966497867952258 (-59048725320447688104339/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1858806491501057479420015100150484111219347248790132613382648437655139089656503350216124301491856579550839137739096395705552186198166783233302724494988728311774523676630920255010551716234254973464631777152081371551448534472334615820176687196819737 (-14732701663853514765981/3875000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1799557276225213418630668848147239842555311113133472271857610292027174693030954180708964194145020957281261253679998148143481675844560186044060046426369126189326684212804690119815334471096885890053033607430763952751708407963001893073330875907608854 (-5900061283699317193749/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1309980925227446826339307788494477975252338300147676030402925422092146357888282921439429134683035617878742137530838674422259665873866197424368752574464334743979167198904471548927410813923817095317622553091302165940679553865019006373748951429366038 (-59066105290402643945907/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1864018847126921998984935952815797428714048848721481997936921040176497067135328403181544182683428934152098895054828421087964888143040553141344870786034804517267336905398649024547209059795696308851948507147325222555706981873813435349139958870331673 (-11815121733829159339923/3100000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1968657679445212945121559185013152948668380537898691056436042046825086310621820892982920619884262934283547271992811408307311605583764129823125118919433594041241683493149439100640173348048240821165016335656801786821749745141391635783525182017757314 (-29304369517718939097309/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1175638380740637473830175933930593631311207753924046217230769841524152166857741201694637769311704906681932077606792267042869487209022459692748502932365671412862407206129466065762191621225949270563185219043421513807133565083911680446443313397518614 (-7344385177708748568459/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1735991615575197169120256960872953189441915710943707512001497609151185386817224237741551927447706342799257475663390506952284693244048498356630058621873842593225183349198582925422806647903737812725488639633601988396632520877064399452331081878855809 (-7353168647437364818401/1937500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1988016357925089075364310810609737026815748147159879457279553895948740769663678674017284229552040472457354941438835409186644859983537210665692722410148595917833645801059362486999140451873036621837333468094799373731276036535309990640635664962965773 (-58334237778511846060431/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 868510182947750350332516410776522795056084206810958533433880114390319426760156922865278520502550776403620590706788351474694730265772642365219182764947721131245302291666481276393428053543962110464604744771933877999100312691506753473906449362473229 (-58936620636509592850287/15500000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2231339732144043651854601817956169764906474090097172272871436479236247684051010932185009848351732915362946623369244057490105807564289272266167170635225339554831623992173439467249601107963487027740467788121766626673854061542424421246924319709360257 (-29510010199923972914157/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1757964832932977908672376751037929962790246571962619793395984821159988751389009639523402385372669996034582430351944835152670545001534631274266327003105343341986095645298715332230603880855898659389880966913813258640650676737796291149130735897039113 (-7321414927932975874059/1937500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2438592820898441723750344065243221023609316220613956574471740264331038666257987645341558528491533344904824294077876690858015134169219321486515639233283506847927392290763456388180072464662422038437936276808906270168962354826500915778346681972740356 (-59166680847627920290977/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 899202610584463008288372471705104528473322142827648478089273106480770796971951081189346068636935675072814642276741224645774601139355646679877323147743846478221856941272912242935360819426298014988053451186012234818596516415651082753542349635387656 (-1888806854847688359447/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2185492522611140325078534937155172472567199404664945820388743454186387907475437836725417290334710427504652949809399392058480349425089887426508360617472304888692183189235105436176134406813953007020740221097483517551686188548390915397715785837003018 (-14581044666234010114827/3875000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1320684494926513458092406946440618956491982567755428478376169141225389077319020718593976836222413694491178831976343706371033020231172900430394759359876696434099193344430142531307462080570602228246789956515061215230064688911099214054475223454482711 (-59121535696490364549207/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1051932647667771643975452092147491706080687598771438824739216022847605437438407613526605893075327711732998706291518249528789866887311485006169401965133257276240380874062980552926844140155771600213578780633081670543050835700560619391806572929237123 (-29546802334659179622027/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2064869626195432209536710286402332173382988868546689445038403864235366614726823473086903417862583419286538218754040576138106796260991495593729498437044751029583842637839542383695247233554683846214506930756874421133405145193753439945271215694721155 (-58991263220194543020159/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 920469539350986120181665629536892532284229846543968326711661264038307108109768983014796385931476688721560119308618396423972137561123377464914016978808317135131060712969349881630132374600636856215601948312280955116436964134166654493593672465318162 (-469997858556729963099/124000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2187919419395394865433061003291022023638491328639543215074106531759924820398747332632114818512738202852473846832589809194444019651684293859040541804358987532886416841860389227337253646402258722898304808463310637036205784891839755589821699362304272 (-29252277583712553021189/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2140969330694066073539492304845614002065836597524636290799426721950216511390409495471824521781670440287583618211661395653291656643183106765318829995112065610488068296382380786312113621150114440514140592274083875096676019337116835821321926208913683 (-915736901764752850071/242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 496116032918325503034276971735867267998873534966064743464735828402859326902537889507640283450225619797626316079818906820050206262829413145565897559277490101464812491441115851808450877698169876223095817370339140575704846880057105773411476581351700 (-29411812820560821954189/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1670517313934563905393894642846456038756062244383918915930763845899921723181367835295470477225150537271216066579010672293747978162710455793375300106915034483363747516139469585238199251188338520226358358378709703230428120402128340894027313546133790 (-1907705847305914829583/500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1367690089638609419177066785930714478571454259769314906007762009858193639755606557141551540760767736273482538706608866635381628166626711194849063263769295614300501645499534364895379233938448581191407271197541118232773159318749875398867827862561047 (-11768304125318435283603/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 853769964011378883538582411450315504515696719155989632440215780624336091614842235798111341646648114371596399135607830083181879597945492587023635481048127736176294857128592241051017383304088506861345626229989895512976811849607895431147336437612673 (-59070722843566864118067/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2075476431544427890228256138185836497597791842677443138496309082164377507492980722307515957417041838424253075703244496742683706105461094952528382084743274712373862137307780912754705114018147308558969209347606310597628330149706780000993066583163162 (-7355111994850378828659/1937500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1849335071890847990353400082655576854635885873500367741717476837697518845762825424929895628560834184089421184063741975500010060177098486553938790684398166631515504552907053308420236646209879896186260412224098509379134895401703805944706284476625170 (-1842737757928277705427/484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1228303088045600912954732233150442009876190303688790264162703869116595951090778384295445848830445815036195100105126460222023333929544912882742663099973215475796798076251459502431308961948854605514601005586678713156327321695874917845727835881312531 (-11825665441021608759807/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2221057054809120668478585274165726103813128093551658059129653011968040240839613392525719809220779787143603532672506879343186549652313991648287120031051530441690919194424733921950761598764719797299297081575353682340163176087408589869118348902179102 (-59154815140523874637761/15500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1013933586934643033522772101228633082983618894507237979142988990013173552655220843746863374951181770215461099949379463941693192007008369120881555687826118809148889608675008733336198694512808791697612373132370797243664102645735833402438249862086786 (-58847400274081617932091/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1866854394217572904170598179489045468233679420531733428844788769274749483521591479982195063098103943822058582919336880160802102151492396184736313878371422891005248101975823816523281071644348240317224716415925213868442568525236022519280154149609602 (-58318081907962583111541/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 963882246395671943483757239443816603743948173140507787949236731988502756676245840148462504703334331382886604752624439698081053314979460063281861736550349468948561616177277750070980958953933355550270088201116530442110489288165633376840608419561602 (-58881316060718998353423/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1334597932167070536096000739407724987297526651702346170811488888679224515890600119889023960752262646640141039591367332807587878019707431973328379171908030888096959762402108567213337728542439552812132760224326011791161648487868493515127790651826306 (-1899096132890801432019/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1960741522107609723711581628218558771088786062077994984943888688853658931279426654460461550721590524445101361162866268009002714642139142935586876948969428056519308444474225880842571545101951850729288900286417655732811563068782835578623292353302802 (-29154546160884918407337/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 601409606950676379460644798345263067295043512217679627650551101757753312689956872574948885827674748368422765206466850817522586280183054648301231222516650623805020056983284089058664424465038121957915548039203466567646581087062344466222399075664001 (-14722689341181300011757/3875000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2170692109216353755088009841457978845932067861495406397154827627243394271430041306615290346603476397540327129149064573320332814179979342762939563396397076110658932545927950931688410135501733231409929565028655940840846557983775410493149123371880717 (-58969182379662677022177/15500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 472414888179830808449694999546038752617005737552650930865168172582698554731644303329516128905493661173311717376455131737012038688409621741165571856181219801275912060387259411915799472576206049559789935197614911931295320325156838456273451946152066 (-1903936272594007186821/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2689890254783453616252045105050791154177203535183321565084110212813248200687906914206775970553673429538353217827895726961311086338043490378879068939789231840114506170682419105955733781655654812625984862861790896690489399298856826256976958280192283 (-58470268376849200061781/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 127310160249456874377437277474041020261273171451262847298341863771572915792660613454037351573397782691590194750389653411178637783205675139494778464633935468565505404916038076821277694595526259615033538395502378153153901096483394851639384738828572 (-5880045387154675105227/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 951379354676983141490825786368082554812616109316757738250030577600619835319773999416890426238986724958327494605810809102723750393740504127932464072842418665101897958496602400889438112405174562173556034828109587243006258139654073827036287556145433 (-59145950684131662604737/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 900487557803223720658027376595554187620287722473940153884808963259533817492585550339888738460499983638805019593585579035956846606528467829393947129772214056703478371309956773972371112416636582674475560597919842037878964122200375409132788037210403 (-29558533628706041907849/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1720944667974913641820108011450326127982697428591910931888641903728102546451323520552167449590916762566762088218112146061653453906922605288831659696747718013185671025149640313545832471612570281447755278033854964083591742209299702298815860150947969 (-59144195495183727327387/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 710236837928482325632827449877668602643382636796831603706984643565438456169953938121570706340805291912481109909132222142472565237547445234309523592412586378764386190640741428271918147449267158440607495326906984595853729698104522700129523995267341 (-11816757284679158499927/3100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 11 314904119450232238162047440458565745718920518610282682543389066419800279525054810108167381209238700998681749055088889934352355021679388666061271704528210183929882759437 (-11772857354775853067583/3100000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤518) (j : Fin n) :
    Fin 518 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough518 : ∀ j : Fin 6,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 6,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h288 : j.val<288
  · let offset : Fin 32 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough288 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 32 := ⟨j.val-288,by omega⟩
    have atIndex : supportIndex 288 (by decide) offset=j := by
      apply Fin.ext
      change 288+(j.val-288)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h352 : j.val<352
  · let offset : Fin 32 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough352 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 32 := ⟨j.val-352,by omega⟩
    have atIndex : supportIndex 352 (by decide) offset=j := by
      apply Fin.ext
      change 352+(j.val-352)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h416 : j.val<416
  · let offset : Fin 32 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough416 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 32 := ⟨j.val-416,by omega⟩
    have atIndex : supportIndex 416 (by decide) offset=j := by
      apply Fin.ext
      change 416+(j.val-416)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h480 : j.val<480
  · let offset : Fin 32 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough480 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 32 := ⟨j.val-480,by omega⟩
    have atIndex : supportIndex 480 (by decide) offset=j := by
      apply Fin.ext
      change 480+(j.val-480)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h518 : j.val<518
  · let offset : Fin 6 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough518 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 518 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 856700139603727392579085767678534736654972027721436503128297852423887232444265327500306815393196588570088727443792266799842623032242099159878350875367711199619752363489143276849876626737812391786974438976163675132777222604507304161187203455688960 (-2949285008727845938713/775000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1927565493517031800634233190409004109090831212385460707984879092660167796975518681506017008923014079084483034547327821489855878318687688182619580399362412754574546150607137585512840579679646198929082470030409701457772278411290757988377892975599874 (-58470628526138886918819/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 944073692372511866242382389972863615982578317795920760957385865287863597823138487609485594766373517771490266018081654484901245646836038245759413295537249910567873660434405513159540994 (-5912547405662956174011/1550000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 518 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 456505969479439804493174330388761464354670945266447599683394309468330736143366925690116507344198073993766007923920034561506182301190201356700298092214089679105050320078404455131720356777990177218173341176691609474977593560354511715618498160382208 (-29407073843395813236477/7750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 708771151052886030840256344837733285568179420398925378615036596788661540065489733115425662421351224170767710351958323865350086736357196876117781560640857209729956750699746902843876609456248528851773853972092160231928753272047019223124940845240579 (-5830713662037680891523/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2331481913682055747130284300068922979265428386361646103161811871501418189527100095327015412550621091240338803691818270771284504574866547209382392022371025014435205939485357128390926594 (-29495455657906232679747/7750000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 12 1796940337989020481197643163373372311990212664301557246422012116623156142464208350864938017563597192576196277156954080273758046277669003459340277510379629789524063648007477920463868161 (-2947486397926122615549/775000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 598178172550004090244906667931363608152995283314754096385870391407324733610028105479394732475200477535299361835505863796871341461962117599102443451946051499564754538880444692708222883836002612641795037709111355868324285717991867913773688582299778 (-14785240442895949264359/3875000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 518 37 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3099355543615650550329026357432911666108711020256138749746417448743064539832604421210263916510804114588468821331196707614039490797143383009499016735995104886230441860446290634289238980270224007418043426159962664560317467932523376544488327965433985 (-57778507680566475864261/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2674326588158484336108046184269608126300968050934987504438449626130975978664979868206537119043137218427954556348968075598899980672975364542319126832161385543515852661792980089471767754521605904587468015954542387862681573879847210601357140673712387 (-59157592758636437958639/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3227234411846243976035866951416331279999737841831170975641071219989060768128023512135309392080819520194218147219530304989649495668893321451873201740256690582193264588313937383951407509400165319130470093667435757423064528513204369669239394161860737 (-29221625997448081285797/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2689503874603386297297160953899386935734010718699519700064158533724796337277528248894688735301648003261867837410204888222411654964222568760671665881187888669761239348268598224107645601711200702911175282040596613221511714105941655771928935561805954 (-11833243547903869180749/3100000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 518 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2247679675464883864879156734023175641196805858475966860664397862034770207591106353715729237859600167407895223794823701571296137017986197483190011146437851800833022522826038446999291486653955702554665677843498059980227165706603629951286780174921857 (-58017465183698943772599/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1182737367700104635222331941813051264276103127197148355539232193793220204622060597688401625356828615924218453858645146539538625329803373211485801638174107525634588173180308397222538776054351800882324135802793582529019686564801000671643566527234306 (-29579472956128716268959/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3040056813123255780668496813978878115036068996488642808839543101825197674209518142215160774370690057547134868069654285118660658875619924360699401756649529160995111059488627897928683822129930091280261813506932177438962798191547909010935451364348033 (-58903849575038919166743/15500000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 518 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 457491350940418069902946940976189921498164843071927348343900918716104056467720242142076380452117676239267504880141111218436374682597786665879645829545577858986161185648026351681614799074650584337518183965046747781510232025974967745985069201416322 (-14664594897195134962377/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2401162547005824411022479001197354353823200546483651645938974643828482793722191958971418053663847249398361913884474226311594392109618265228216959356604158549426253597577062337339920250892432238726623707560026616400530135157520096528397660532535426 (-7296143032641760633881/1937500000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 1913367623785822822590192858628181697232150365939138066233059680249187329906109792919873350309934764255861781144861703475861645416202460631761191469384773612079933946560341272808108651279256053094478867223914345568085864451549635867128457270415625 (-953405257406720353323/250000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree7 packedTree12

private theorem packedTree13OK : packedTree13.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 518 37 4 :=
  .split 1 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 518 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3169192237417408155429394470659880095653997183781830317724048031902834777424745383616032098838732236774794414894070706186510622242162274340319915828049673771616764253439777122593282399782862653616513046206559111548945856353910208820861080531738752 (-28819237070804535186201/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2772064077632607516273058574651904509988500387305681304712590499236315084767925620791438343381731617938749255410241860090278941727365638456205959113647351526633571087660422171443621054540883821691894790403928689990770886339461363740225950339059976 (-739221672681233973351/193750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3254459524071721919042152777315415526048306858794164285701878252035599982823756806016327716300219803522307980040212229114020960570224987908302003398220714769623526670488611400208559735730159674886062679791005073500444361920823778400949654765719818 (-14597541492937643139723/3875000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 518 37 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2574967052079701057155101361148469437032877403555954188525541951012766292060076495398627834887871278954601491951897911433102481878424556131635007510850979793233199249644962170781583709686875068171620363579224354985049231126630685339710611873423488 (-28975398104984721748467/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1163478891765241571225003299349486523110133224974717931762270100638775016203827947315123998109547687135977930182367445823988472786613567789608787967589656597796062764993583325190729649431955778136695516096049770280398780169606560613765907720831240 (-59145837454458472995201/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2402209946210413861147066551229699900064320049932473387846534325740698473571800859520518725421212109810404620661666241809711347519851914094877552216142787983942370834980571758437699794183664624787454933516326496842110316507538317388924510242758922 (-7340718901549359745251/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1705400979346312132349591277038147429512534624862704747474552654977756873825893072943873571324510108742171696124122667810240084329765794448277007117783223742127478562946962409135518986125432982706424100065799938231647292748081418956742349463347330 (-59155908989802108292881/15500000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 518 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3008508561462242480373606511008205720182642132588028666081355347630743553401122826875540646483946511129773794641449169895400511204645444560450285586051920854230255805637122839064022542930335529144191372658576680424418810126979152754758480411775245 (-1473524400170305976613/387500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1628046750444766799539694595094740056454163535155689093449185164158998279426390387270954761379506099652890312514176302134744080134942301819021084664008874595390462761786878391449365495201486557828267066680318493103402005710522801022314494453895437 (-29327549025067138763217/7750000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 518 37 4 :=
  .split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 171263393214107726311562534662700619827208687631454643385447386901502360041194323473383596475853863527163264868698516026044225039788622813082257440090365878443991409726908799173448898646947533368364673389439141154798937123708970265401679177986178 (-59080503672580835561241/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 111399418263869601547081514611223086375966607854476263102113718717258498376689708718951928483090298226723804452049531808237907297246900349396696407716863874905824900402717703680087949697887171920074617107385831341469386565700765068893082787602560 (-29575047261350708492313/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2954660463923962202201209265064539086473977876661387124540800712651056959546473959871336766098218960461284132314822654557090354854921997882433439783872255787732961723919349482308581509972334243796420408727124992898210779458227109623750494748430604 (-14790380646361574969463/3875000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 163706683529527000672008307204029780112177476639933134653741958256894309406309470234087052962566265682090344384854960973816377380025120901936847333855446833314022245168715290833901848406944394686256402458655432319944350648947077099508988113342728 (-29430623250074841675849/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1403994823532502462101306447970198155513731679703378783964432636254515183549855762676542348492357995285415106286303166660663122969318103002836960455440076924810518448151185646386173236701372561556221677992043541296674231853539889706552309672595720 (-59121752484481539347103/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 395220483249223528470170471890791614810174613912913080693647420547975809476675937516099445479973180195292437274884235919634620091284412606750606398120969461981005357062741461434096918887102534791466774032060194755603488716187226532045076133605640 (-2945689390027446178197/775000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1184725816488466023766594706554729704436240351585079848772241569040885905629009307967206936496803273493268782814106232747354584135859142871695351954160975301246868941448025630300803204234027069670921780204252765499504289030840006319258442254192908 (-11798051752362373579791/3100000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 643476130440929962141135388483256983008061165166043240399624295855542546943290228774193649489499878545292464325048508382858686746242557463035607551168338213868516031335368649591644962059502641018744312920549477367638294467185969229701601504739592 (-59036800691496339753741/15500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 518 37 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2976264830686492276027296967558680524444584464932025680742751706807689064811318917900310242862231534885192237534160450590386349535218359161044896671300875107278379334774186147837337907587046275382436139266820978459482267160099664361805055720444170 (-59165247615405637343187/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 2130698194318267787569023524327042152225661405109464093928683349405785553722821551586315427695416752201016283132850182751963263284274478933555953061450527130510604463654728417400922378 (-3693322644171696860391/968750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1365071148829301476844645776618325164529707263084432314756920260377572550778474589868143953103314321525169998527033200093078013387150083097152397628876335520105772174829883098313178381328894580415420678546047201063408456201894908095821658307457290 (-59153545923742551231219/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 4312283844008059071947725977822260220706762824083070394934095707673800473269713892106068073575331399131858332487813778190922860082754399780903660713910390598484425123214176938597474570 (-11716106470875704297679/3100000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 676937425023964554249497222325653835160966634425834137689951737618517216573090493067889208341045078877324401771056520708966178501292742964586847826129465976514339888961585808799732431890107755982550591036905859647113068047097537561588242967957633 (-11813614425272442978957/3100000000000000000000:ℚ) true)

private theorem packedTree26OK : packedTree26.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 518 37 4 :=
  .split 0 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 518 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1285073338721364994323732831457286873088581917904747740701776059659513651821423624672354145289843226771250920537880806733798096715105374907007222945519187427726236869919454069748866002302544000177911751889580948290717300296543776860116449113952534 (-14783249572459073742207/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1210535512415908100873358107726246465003448236662897668509860117209068370848827820108754222421363080003171021833911649605901108457245867795225705356626706106480671333104023676232088706289133689485968003424998486093344213175442523830203696059797782 (-5913704258961484918593/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1768806138805174315966111991233701071420812546207269180506276624796552909041106849767514051662891073285316880744729626914944322845940624821446424603495083663762865806837053114731879547696158745750023811629704474475808352066079106255651865364955265 (-29566657942943211563757/7750000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 518 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 710768169281670751384347031091044592987900054955606066618571920866945290019137181344893270895623954893851873273259367167846153285443626030450291877551148559529540345879364472935619572617408635526632655575121909278004922208289605383353757338194203 (-3671176993002688370931/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1788631708530008584087506191366274232232052595323539190349308661645544147624400984405256180871192832971272941661794738571239247794434532168858331581815742431120678386433288231682625305387082769870014760139986988426836820063534462268902328283078940 (-1466371501442404207473/387500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2307247835415457054436583421375162799694793642229349437199078127907416070556222405741478398092971941846103232768644261282459767773416758156330846808734433278773849976234236667382204460640302567897048947787799655567036011009982592536312590568542491 (-58615524780645986429817/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 566880205852605886669524947699073533876320994952165106926273386262268128098411144028281529831688409447072386114622845735545704830111672033598394141160360894289797598771716339898782564601662103041936096752352736313501339933579194535627522201637149 (-14718361306389880962507/3875000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 1777937567820101172123827780675752129409586712641628080282827225410358485151957905196285093837808860573848539746536019800673229766227716314948640321881287918499831293077449883877164027192937006261798783781822228071784886069393676322147659249594498 (-739083492281947846893/193750000000000000000:ℚ) true)

private theorem packedTree31OK : packedTree31.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 518 37 4 :=
  .split 1 true packedTree29 packedTree32

private theorem packedTree33OK : packedTree33.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 518 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1441187601504811470772988999778886852058516859363429437857311375023051456557197057132231964444426769997348920561242985524702982752000564862535719499748282505283743094398061658479862387063406440274746984981750972710107485651976798701690604598485270 (-7342604305081834089627/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1065613668139638665302237246867039571466370511495129101755646150975210242074531914482155685794315971039151923449912360686493523759425364211989425770841301382411112129207945470445285409661342325356565331958711752879581770689373692505966497867952258 (-59048725320447688104339/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1858806491501057479420015100150484111219347248790132613382648437655139089656503350216124301491856579550839137739096395705552186198166783233302724494988728311774523676630920255010551716234254973464631777152081371551448534472334615820176687196819737 (-14732701663853514765981/3875000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 518 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1799557276225213418630668848147239842555311113133472271857610292027174693030954180708964194145020957281261253679998148143481675844560186044060046426369126189326684212804690119815334471096885890053033607430763952751708407963001893073330875907608854 (-5900061283699317193749/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1309980925227446826339307788494477975252338300147676030402925422092146357888282921439429134683035617878742137530838674422259665873866197424368752574464334743979167198904471548927410813923817095317622553091302165940679553865019006373748951429366038 (-59066105290402643945907/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1864018847126921998984935952815797428714048848721481997936921040176497067135328403181544182683428934152098895054828421087964888143040553141344870786034804517267336905398649024547209059795696308851948507147325222555706981873813435349139958870331673 (-11815121733829159339923/3100000000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 518 37 4 :=
  .split 1 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 518 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1968657679445212945121559185013152948668380537898691056436042046825086310621820892982920619884262934283547271992811408307311605583764129823125118919433594041241683493149439100640173348048240821165016335656801786821749745141391635783525182017757314 (-29304369517718939097309/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1175638380740637473830175933930593631311207753924046217230769841524152166857741201694637769311704906681932077606792267042869487209022459692748502932365671412862407206129466065762191621225949270563185219043421513807133565083911680446443313397518614 (-7344385177708748568459/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1735991615575197169120256960872953189441915710943707512001497609151185386817224237741551927447706342799257475663390506952284693244048498356630058621873842593225183349198582925422806647903737812725488639633601988396632520877064399452331081878855809 (-7353168647437364818401/1937500000000000000000:ℚ) true))

private theorem packedTree38OK : packedTree38.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 518 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1988016357925089075364310810609737026815748147159879457279553895948740769663678674017284229552040472457354941438835409186644859983537210665692722410148595917833645801059362486999140451873036621837333468094799373731276036535309990640635664962965773 (-58334237778511846060431/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 868510182947750350332516410776522795056084206810958533433880114390319426760156922865278520502550776403620590706788351474694730265772642365219182764947721131245302291666481276393428053543962110464604744771933877999100312691506753473906449362473229 (-58936620636509592850287/15500000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 518 37 4 :=
  .split 1 true packedTree38 packedTree39

private theorem packedTree40OK : packedTree40.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree37 packedTree40

private theorem packedTree41OK : packedTree41.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree28 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 518 37 4 :=
  .split 1 false packedTree19 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 518 37 4 :=
  .split 0 false packedTree14 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 518 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2231339732144043651854601817956169764906474090097172272871436479236247684051010932185009848351732915362946623369244057490105807564289272266167170635225339554831623992173439467249601107963487027740467788121766626673854061542424421246924319709360257 (-29510010199923972914157/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1757964832932977908672376751037929962790246571962619793395984821159988751389009639523402385372669996034582430351944835152670545001534631274266327003105343341986095645298715332230603880855898659389880966913813258640650676737796291149130735897039113 (-7321414927932975874059/1937500000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 518 37 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2438592820898441723750344065243221023609316220613956574471740264331038666257987645341558528491533344904824294077876690858015134169219321486515639233283506847927392290763456388180072464662422038437936276808906270168962354826500915778346681972740356 (-59166680847627920290977/15500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 899202610584463008288372471705104528473322142827648478089273106480770796971951081189346068636935675072814642276741224645774601139355646679877323147743846478221856941272912242935360819426298014988053451186012234818596516415651082753542349635387656 (-1888806854847688359447/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2185492522611140325078534937155172472567199404664945820388743454186387907475437836725417290334710427504652949809399392058480349425089887426508360617472304888692183189235105436176134406813953007020740221097483517551686188548390915397715785837003018 (-14581044666234010114827/3875000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1320684494926513458092406946440618956491982567755428478376169141225389077319020718593976836222413694491178831976343706371033020231172900430394759359876696434099193344430142531307462080570602228246789956515061215230064688911099214054475223454482711 (-59121535696490364549207/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1051932647667771643975452092147491706080687598771438824739216022847605437438407613526605893075327711732998706291518249528789866887311485006169401965133257276240380874062980552926844140155771600213578780633081670543050835700560619391806572929237123 (-29546802334659179622027/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2064869626195432209536710286402332173382988868546689445038403864235366614726823473086903417862583419286538218754040576138106796260991495593729498437044751029583842637839542383695247233554683846214506930756874421133405145193753439945271215694721155 (-58991263220194543020159/15500000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 518 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 920469539350986120181665629536892532284229846543968326711661264038307108109768983014796385931476688721560119308618396423972137561123377464914016978808317135131060712969349881630132374600636856215601948312280955116436964134166654493593672465318162 (-469997858556729963099/124000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2187919419395394865433061003291022023638491328639543215074106531759924820398747332632114818512738202852473846832589809194444019651684293859040541804358987532886416841860389227337253646402258722898304808463310637036205784891839755589821699362304272 (-29252277583712553021189/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2140969330694066073539492304845614002065836597524636290799426721950216511390409495471824521781670440287583618211661395653291656643183106765318829995112065610488068296382380786312113621150114440514140592274083875096676019337116835821321926208913683 (-915736901764752850071/242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 496116032918325503034276971735867267998873534966064743464735828402859326902537889507640283450225619797626316079818906820050206262829413145565897559277490101464812491441115851808450877698169876223095817370339140575704846880057105773411476581351700 (-29411812820560821954189/7750000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 1670517313934563905393894642846456038756062244383918915930763845899921723181367835295470477225150537271216066579010672293747978162710455793375300106915034483363747516139469585238199251188338520226358358378709703230428120402128340894027313546133790 (-1907705847305914829583/500000000000000000000:ℚ) true)

private theorem packedTree49OK : packedTree49.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 518 37 4 :=
  .split 1 true packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1367690089638609419177066785930714478571454259769314906007762009858193639755606557141551540760767736273482538706608866635381628166626711194849063263769295614300501645499534364895379233938448581191407271197541118232773159318749875398867827862561047 (-11768304125318435283603/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 853769964011378883538582411450315504515696719155989632440215780624336091614842235798111341646648114371596399135607830083181879597945492587023635481048127736176294857128592241051017383304088506861345626229989895512976811849607895431147336437612673 (-59070722843566864118067/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2075476431544427890228256138185836497597791842677443138496309082164377507492980722307515957417041838424253075703244496742683706105461094952528382084743274712373862137307780912754705114018147308558969209347606310597628330149706780000993066583163162 (-7355111994850378828659/1937500000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1849335071890847990353400082655576854635885873500367741717476837697518845762825424929895628560834184089421184063741975500010060177098486553938790684398166631515504552907053308420236646209879896186260412224098509379134895401703805944706284476625170 (-1842737757928277705427/484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1228303088045600912954732233150442009876190303688790264162703869116595951090778384295445848830445815036195100105126460222023333929544912882742663099973215475796798076251459502431308961948854605514601005586678713156327321695874917845727835881312531 (-11825665441021608759807/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2221057054809120668478585274165726103813128093551658059129653011968040240839613392525719809220779787143603532672506879343186549652313991648287120031051530441690919194424733921950761598764719797299297081575353682340163176087408589869118348902179102 (-59154815140523874637761/15500000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree51 packedTree54

private theorem packedTree55OK : packedTree55.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 518 37 4 :=
  .split 1 false packedTree46 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 1013933586934643033522772101228633082983618894507237979142988990013173552655220843746863374951181770215461099949379463941693192007008369120881555687826118809148889608675008733336198694512808791697612373132370797243664102645735833402438249862086786 (-58847400274081617932091/15500000000000000000000:ℚ) true)

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1866854394217572904170598179489045468233679420531733428844788769274749483521591479982195063098103943822058582919336880160802102151492396184736313878371422891005248101975823816523281071644348240317224716415925213868442568525236022519280154149609602 (-58318081907962583111541/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 963882246395671943483757239443816603743948173140507787949236731988502756676245840148462504703334331382886604752624439698081053314979460063281861736550349468948561616177277750070980958953933355550270088201116530442110489288165633376840608419561602 (-58881316060718998353423/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1334597932167070536096000739407724987297526651702346170811488888679224515890600119889023960752262646640141039591367332807587878019707431973328379171908030888096959762402108567213337728542439552812132760224326011791161648487868493515127790651826306 (-1899096132890801432019/500000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 518 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1960741522107609723711581628218558771088786062077994984943888688853658931279426654460461550721590524445101361162866268009002714642139142935586876948969428056519308444474225880842571545101951850729288900286417655732811563068782835578623292353302802 (-29154546160884918407337/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 601409606950676379460644798345263067295043512217679627650551101757753312689956872574948885827674748368422765206466850817522586280183054648301231222516650623805020056983284089058664424465038121957915548039203466567646581087062344466222399075664001 (-14722689341181300011757/3875000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 518 37 4 :=
  .split 1 false packedTree57 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree56 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 16 2170692109216353755088009841457978845932067861495406397154827627243394271430041306615290346603476397540327129149064573320332814179979342762939563396397076110658932545927950931688410135501733231409929565028655940840846557983775410493149123371880717 (-58969182379662677022177/15500000000000000000000:ℚ) true)

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 518 37 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 472414888179830808449694999546038752617005737552650930865168172582698554731644303329516128905493661173311717376455131737012038688409621741165571856181219801275912060387259411915799472576206049559789935197614911931295320325156838456273451946152066 (-1903936272594007186821/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2689890254783453616252045105050791154177203535183321565084110212813248200687906914206775970553673429538353217827895726961311086338043490378879068939789231840114506170682419105955733781655654812625984862861790896690489399298856826256976958280192283 (-58470268376849200061781/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 127310160249456874377437277474041020261273171451262847298341863771572915792660613454037351573397782691590194750389653411178637783205675139494778464633935468565505404916038076821277694595526259615033538395502378153153901096483394851639384738828572 (-5880045387154675105227/1550000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 951379354676983141490825786368082554812616109316757738250030577600619835319773999416890426238986724958327494605810809102723750393740504127932464072842418665101897958496602400889438112405174562173556034828109587243006258139654073827036287556145433 (-59145950684131662604737/15500000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 518 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 900487557803223720658027376595554187620287722473940153884808963259533817492585550339888738460499983638805019593585579035956846606528467829393947129772214056703478371309956773972371112416636582674475560597919842037878964122200375409132788037210403 (-29558533628706041907849/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1720944667974913641820108011450326127982697428591910931888641903728102546451323520552167449590916762566762088218112146061653453906922605288831659696747718013185671025149640313545832471612570281447755278033854964083591742209299702298815860150947969 (-59144195495183727327387/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 710236837928482325632827449877668602643382636796831603706984643565438456169953938121570706340805291912481109909132222142472565237547445234309523592412586378764386190640741428271918147449267158440607495326906984595853729698104522700129523995267341 (-11816757284679158499927/3100000000000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 518 37 4 :=
  .split 2 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 518 37 4 :=
  .split 1 false packedTree63 packedTree66

private theorem packedTree67OK : packedTree67.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 518 37 4 :=
  .leaf (decodeClippedLeaf 11 314904119450232238162047440458565745718920518610282682543389066419800279525054810108167381209238700998681749055088889934352355021679388666061271704528210183929882759437 (-11772857354775853067583/3100000000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 518 37 4 :=
  .split 2 true packedTree67 packedTree68

private theorem packedTree69OK : packedTree69.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 518 37 4 :=
  .split 0 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 518 37 4 :=
  .split 0 false packedTree45 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 518 37 4 :=
  .split 1 true packedTree44 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree72OK

private theorem numeric310Collision37S3Grouped4Support16Fast (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision37S3Grouped4Support16Fast (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision37S3Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision37S3Grouped4Support16Fast

#print axioms solution
