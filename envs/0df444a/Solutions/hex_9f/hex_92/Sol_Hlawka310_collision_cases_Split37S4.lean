-- Prove2me | solution 1 for Hlawka310.collision_cases_Split37S4
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:24:00.542058+00:00
-- url     : https://prove2.me/submissions/6404759b-6667-4597-956e-370282fac7e5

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

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[308443609748264697930192053460025578111359539149963707690012291110747307901669461322537507800156846985600772122284925419305564158228709938836862052781420163023199488294242194468732481102947860883949743825553269215045707135693706668857509680108011890388989325857065612668655414505411329645830871703839555242356852882075283863272403310198754289688087221039760196514773694653771743395662785484948449874794679922366858,
  371648013640028408223879574496223943098260984508999980924785336023893033956418016531460990895734076839947363373994722825552335559550376310267383570924529331944541043927968684923191774182347661883331814373698251185211599659856040800172671027516681071899556630276765772165946140244001300702017639006468967405074925978743981731832816304976456592158847075715196464205872453323776445352227912253820923765365207759703254,
  94419805921138542299227339824893840045332582173702755196224049368450711146605940608845531893149964657634956006127252831117992228698149970289367592720567943646153781419612593274389202128990341053689385254490464676614792996945801658202917460649876315135203339543025177966612168731036055414470085037010191926991802342738290356850611152744042204850805250921315771096717046792899666916314605718643707052693092456694198,
  82731520069213193627972313729474560914177684898167927761201577759186797304266917041632788036999283449507617138744496290606119783300346139808023207321211374656354776999235910343659173175528118960872866032850688832386973478119633613246152147086483555424517473963154588554673448389872914787939145945628804822151386698182830491549261144652726534259207178077542597579436826254015200669704813219410797200585389731882560,
  179953566977966152274051657636061367616369475143887406285136559264681856895931985647609260403268889121149102231566313296939573354162283270647418014123126409485403098681986992150928930887733747086404858223665170717473399621347261850608519117152237478792101762461752344730091640489107603881208400800715167625252508845084938250424254765015254335604103513826216847422401109570567705089886165852485135832814466122695408,
  756777112279225178438982320604356604616008042132204737685785182939345182681570110970026164986758451883358886285552756607744486359051358737619896430270172538338015180509643517387193535832393042999283339021040535167225528771219709765856982311266673191918943005187671155328000107304193302636719911996456180518639071372056609032399330692115195646135807588132730751759739660784460943184774425390258733991312242748856581,
  687196021488136960784179976225822055481449015770074215689721486649131765154451494484428020734589720626344180197761689682318806297961659073109307188506557300804046548477600457165149230005775309352707860621915890678001674278966581876775593590723338164671465180912520949875839732346490036999823723747032048853096792768671754384454872730559794877072926101364992288927173732401407343608062349689397711035485783938429141,
  723455422750029635190474790134526870091542264700228333994333746797323626153929271241703567497218211125129070508847049959947855142335833235558158557615163690111423605104389818441029767227228161259251071530237865646025792164982747839208020916648674237172447671861588394459954825593393564963869193190992882032945387001772143864984235839181926702002984750578488195948563642971325793895707843491056654891154346114263849,
  70392376424262139902714076486339298720176086952614860760198661027365036540505818374302932306724748158046897634075922614644549477415525830019665327701855159349850587648247444545096796988487057637155753301711702813836780684619817604351057196692227320740340777668270361235371628834843865892952136919501485357697255010381486862108053691958622876773073311255074985531648672049005104671608592128478615409121234298470156,
  634289749627089983285997027787737230649219993288649703589939772471004636600067033793066362361723854898808805047306828675488917246007391957413219075452333478157244094574518004606104909778791996509223203342196628338913644901696857181380129746185153991112433438234450986650712436789523406837393204056959506687756955878771560128073932787383701683656661176735658260705482385767531753968865902835644301735268965489776787,
  72564053467780351167927908299809286094712533211870151580229785702836974796660986512536929590216478193195446667318505398763359862108152162651940780533153733175451470044864864574651242182309264760766890625011062025145108195925577586013046087256784151545792526852483218007767163438364254557105597242395690007746062843203760366412442789482921829460816218014241694546431106186239028634123935247201509504924041469251036,
  696788376766046949156901778776736736861979545469084896565859063763306068430052938613569619120415458335500864094865813578998941424583778368043451306139670362337791923641617564072649588206689512820593400516813556076610975034255345072154588482322915236776941630640467511072255851033011730577403722005411564000223173576491569652868532236415996390757397453532933881853449363265856323040333158277011852834319911943731090,
  614511878484561363229497961973917239900097067976894720521460965117747470406837068482462383434500346229620265135759956618976604030832322415360290266169434440938213274912526859616316568079364870439464132844445085710719263006239695345996163334864638009539322405909208520689483173416104052092361661314322257476458303636520658120024365180494199368382900028923347438444221523827238985914574584745208990175034180543327298,
  47450966420659225765087253847160886470620921404059482626321145368779661868007575932472706215371096286540173690464846089544540646558761749012447264755561901201896887233661412688258800283954469264157121751998379410440334112168854617160382370601336908689429301134610432619795834097660612417772706492247724879040362099276958020269696247355056288177956223329078415004047240269172247416575728601575732410424196967885104,
  613191953584091633156801019751424996970826257634140583744089710638884976634508467185180025640076498652635257277677661911826817898550936491253544890860060502478317533693521996897846128520023566448879591569771806073843999853640841916112455958462067723296146371202497229020716170794372659800102892343472876363046702480544908105717492715924310076887787404791753451412217150765639534825190489434735836246039182350946396,
  36110903201611387603277681529833378678704232317936385887289777427814727370810511405785365749235583520506106019576431437997595554211537189167530441905382079169049206870105216344631618473117704444160082775341662849784577440613973969763634084580897296026164493087298831198398225959471088587546378214118821971299053933302536488506698905910848600289349597878460377509757367046221110456027270415536339234533575760081212,
  731518418535942583443638570762524512645690363887814065277748411114529811438766559514491011979840132165906085643229152921384395881188166952276489877517938772286521992062759267819714430696066017955655712357976769252396798847978164389355460444793231469050690091027027855591725615216933855909704198385273848076760226373729016098787836979801869738012768601924907817952168766588660946560413079773528580008801092132846664,
  281433401092863566751190615585663901935713317727592982214773644052825403836440140873399787823978499705468784040352177136452921501066511023449093484730704420352092907653891263339494549312234257346122076213336419221920835627118371087893027399090761391729552294415809915907374233195635735184197591828585347732332188402305743321816833397646945078465324286444843482531735617612822800918935174736605328743133644460525242,
  649262317332274922766921357265756341570750303858151413475364477372702625120292897071369522870788136329343893291915976368904320973798708983795184095679951873342986932686773103769888154232643846088351150772891307819729730807428873936528987405541651921213813023133799523256388086762698657175588986982147488141574715535059140107015904914703326639028549897645985408051563310294365386049858476969002104010983459243729635,
  678800956566104944781260688980390045674722662581526616516347748106681182606288096780220116569535628894402914035270598792780928052800102023353778253113354261707129091573298538020751339758541500790818642718789163085749790261963634983957668628077305770168345660712285055103028494518127173174289582063793487923831609791248478342977540989573706017034630571596541535621382874656192173054767065668661955371657359042452334,
  625504869428032840945143062924847833192506521348343070031586910223819827385003343419802619108089751104291304846747760944395106507551161903302779818776146773961776655714144534726500734419559283356671901719251182872943826238039520035224331744634313997005011200978309839205092381386953362433408102716801327632214530772921763952407381844248440028764799892144709106500065256735359079629080254450390240743265215911455118,
  651298015029394317682716905540739725821352409239738394800546449347010888021122776731605578260658096717251803230538645491152044298894537359385669375470614120334511587537388555730926998611346696004485130654135664966563063418187116899715100102916512182109609558604867278057754985558448892895513276537488439489126914814077349375353214188386639551483668955452689535258039935611585445668098229395683231387591940345903517,
  78001219311969601665516901778416305957205723452463041876282359223886505011151981901370341635675661978838873055745787011392819754684937240989009534455262864273076928472786936311914911188994221282109794337572764103668594626403411559905474184448590106267048775008357318351830694648585104735907291079905952459699761379229672579835407774700399192969108381757874593724751577831038604894676179563778158642696072172934073,
  158415397908984944927138944824750578573597164477672058839257038043563065457465646723620753324586812154288077436581859649814266702389368666199633673617185765907389113432645428772776118460663360856202425691388807908808687984827648826391376150948139257230987597455266167444981877044649256884551746986583453132257344751529258312311681132344572893143382848988740838646205790930211556030812542569131617754253674252518141,
  307777657032825576030339808338817235506987708419754251632064815376009864558337070394058485841545138424788442985943322113978296508189222695222476814372345258991576710913410462047286648386945265045436519035199299552521831267120319469435142640418251683720587995489782234819216121326579920444459128046998763645294280453125371120056322338617786736214766686716882252398361433613984735785286327009761502805129495151756800,
  614097875297168700911794637853573410412741786622359492792287875770808123864224043605463447139937569901152611473695254382404559698090495730286322006140126976926069593902824065227143777679210949082234794958516764330624398218922099486780630192009435892727060513895086177949307630625941765822009223531390890076381976221123547288480937007281362041962691404400092563391676859746472567403504976622330886651967999390556755,
  753682157442542457186536356372896765136515574219126734916883710928771210227285958420044241170839462616864559351924394369008823676526893896821559224453657417598270792937861661967512910952793217367254220726864043992197198670705804167971720219131200663813219631046858360791978982304657548178513236935881457887667390900779893806507513151899276134658855095806751643378683835196762444106366298650529020015444437004889430,
  772504428596632020828132544470376783724328456700330756216940611673021255473903630744959443219821933567639389974325733802367094662095648787972959339171588532684593173391983660078977459285978354659216088978761673419145892395510278187657345869159427648517583320766218949486380560054356538860780594727316646196075211904913479274658591512504910535884041611327285507877400656897194418670635404481302169766349448700064975,
  831939415092644771634252543807696446647494342085443405755042578824373946782466864787327349469284711432201903759153424475647498479897703019595501645096857653745713183100674503244123079765499096561793192850437619010599671823293641162052187027427363024185756494159659146142344258853236747562968633049637486807507925140240139377520923776368867216563344571123106349100738323714501044313768027881075241046139955667022779,
  745788895752019600392654676434467092212271962879620190220243529357860068115782540933947373051459061839726640517751227871740253191559560369548244782448479132169274468127734682811531067389231735076256784104124798638095715421798001530524877398544646235173659968379361307894655648150012806912416889922239175719514047822345097857354449383599551664737345471611756031418244113618211980325328002893683648008908298294151055,
  39954567831457288584911171853140350767946735882356883986994495140530868792272401466659727202943570734023446032888465251753427155160252736242053290615128013948633102458797569618690717921592495518428672345894304433280145799229735631752236906035103117008299463140344251250624831960914236568657425795047538515801888682490899860467284319263520861850353280812177720056503602579026174179610807240719628177944125174005444,
  826060022165869140328580188296114823255525380380665308570845045260609308622646330788936098480404654062223510494037123366884312867807016114198549447639506417226768557714437939081555684451020221027721184926257092235708385297477252981422451954020058507791596169430218268263834778732102072235638937362623902321442893044071966375868564819196959871691248251688544417615970281927882079729246898282749889137178674269705384,
  104976841783444243086000202349764025445044647046339969465099696070465732721692330751069525740581373570537740137983332054688951242418980136909763782462973075399080869334733608228021823143322991756260486901211191213150583987343540883952812698252793513255041822279757842639186638485995462719120819726768526506604034896130590374353551557008828322043789229928467373303056858277096566873246986905974234685672131306842631,
  888060464371470234134889725983456074282697402309258298930450687005443494569738666589061060316739020506481394727000789209260911725486335729418072523385228200089772447001474373416098337527143568736331473063451416926770354628578838024137618633450050996440130326433117859483064360361827027341777364014188740706574524058781929640908724036538161123618093282714780619675080831901750369898155440649531984420369725533692460,
  42873516790395166568037043426584897866181606035797784152141926222046790761988420278394616399008544145470986677397161720175011606898834692924088429022191592802241571496673804818202655662086687453719530674788310230965858283137278731006471465347843099379284812884790431150690837788934059879764864768622378886622234552349182987723809121892993416082545343378546609524318066706733891356615427673876063781209622113481876,
  880201029955464655084367232104261810428398546005946914773992983531844269403500699012737827556528260843985364040569547403964979531434057324106212635237718255576054419048483842371787586599927792723976644994991419585097329820012690811984662209728049568433075346834614498333017018280959127660717911992395459498606765533786629019851738178598516344219113264230328930499772167755190101939608964594498913413334530802323612,
  92495692160497869437598282783502789225445207648341459916339294139086043095857413954868012998998604365886093682298275677756791030335327529619117983877027044]

private def model : ClippedChartReplay 64 582 40 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2013702761249/5000000000000:ℚ),(-673687921737/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(1449638777067/2500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 685373817721989209132166481981200606088383740485503647749677749295916803561378873170014759737693368441103190554793359939345289446922366704274553726175744377514792053704093930145230182632265720038308930874590549901879969453651139215167657827676416 (-2387505378728667815717/620000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2524032902895520668969716311180357965991605266432390952495309630952809840000339964712335564134919260111950709851907988109599604494558670271114204569112609779404333662570060403580402079612065180228075974437225602095465048985388310736588720200864002 (-413708526172997490859313/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 1637909032527744357703965093999635828833752957717185440860077433742167533753818718385156684405458594382863961112652338652346622491720888986039361190139715703163230437635 (-104546845129668434584169/27125000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 271038351801446205287713689478933976406412154196397541883727338960391771179777175165069808886791339470637708453110488099577609488260541395559726456528137849717952750109202639985926668142064590693529177960612623981466101897030154390303362930524416 (-208506698283505056262307/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 656424476780053038145729235865290078971904428957889613799441394639999298759752170822109405193219633316096362123716102422927145221388183678490809121776797761831912892625709198072084627763712487908229655159139901169573143664521133772329173924528387 (-3694106743747486056501/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 7231827935173462419284172361000340645794722869867029254300686640565169763162292056696381257389420158124446003006348499911734395022143700418977818788413093013728331417417352842536226945 (-14965779287321720359831/3875000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 5217239646126100509418048970795977996349197653953217022491388988663769544778492492142758131034631725673807944840214828465533236209450696852485239303637372896463996460135793109301018881 (-208631796644221506190921/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 723819947985298157256058349361282923536536786119771233361894220039064829105302528580399057155250567517197441978963880550822636002311042433221464395105349751888717556631202860008437891779944036820442621700929597024572220073089082828914764393066626 (-417332352656947781168061/108500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3152379438104322830560555957213800916815086981269351202635281060070503977449331078825936059216972313885436457186810686216837620931326526592271743013978646028616910541629524262678788898833099086034991952268994475242465771677726602371125789882769537 (-25663645134453028765217/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2556773713309696125540360645776041680713670943464231092952811508332479371123544995797748997907938323775033006264133507253225268312225285255944630993510117284962833519641691386028769797535540152686965323757146306584446367490907156114896444564259075 (-6548654348337953018157/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3192118538041256726757168305979026600418971231978804322058272686902238306993895859098969398869288668992777581688434846254803468300837661398810430075578067585554945389335524006410680705129494928868763209714681467549721895519003925844120355541905537 (-52381933026565238501247/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 686892119398970238701683730993328762514606812519919432516774983395749571753102696074406471505382855265145726469064376725172025035237456862138475808205261636599587606492830163679181116227456706159306632482114691936486631436503984290630103865946242 (-25999839408638992106737/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3167276667943043769047077256345806656311078464407578260390007044111233811960310733282935106192727592194120965724145395112296077211109323464614273682639975173481309101773987363649744804741036342493781850633719427779393100716517659492006576857989250 (-205217148227374317843153/54250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3118028354298469626784645599610227900952184990789864724875238542864656303370417601609786569454764065680662473110051188062956725465701123529062244843040584280054543494506704029568322032676645405797846294775939416618389975683048242731982963465834625 (-921764394470488560227/242187500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1432261370215283959500387485097324020954637538060113913117425549070261415042248481157076711302042349699829906601017525209271230246121836269860036237685974351677067090439876071540199684573658273051879926610208001534826173988358048120103686643904770 (-104687991273339333622923/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2410251050677839332800683195904266442243582895705613250302588601549915180204570827966215012805225864766651713218232021369113700500746970282334536867561450173319330492333864959619511759717861809895188554650808393991330223072437420795957770587398273 (-26004109744935680724243/6781250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1456598424736452251788801891893616957667563074452919937704059993523487763120287037708272095303677778766560790976263077881025505095705089362134696035532851681554885579072588780774259901509903686098727168830726892144367737597633153902971830625714433 (-20823119513515338814457/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2919188007628404426743966974480062148516578518148102009748615482827333683077580211221370060007287621934942250818870423143871085091317781810653098813783976089183249285694131599864338144374190703760702680384035154874214045942204866346117902804283521 (-14719333637957344786077/3875000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 704777635533944604668566412233168406056861216571194313323923967529559803032102058550715412473078235221283325701244240658598485452354396579501294319445275757700938152716108857500247748163302353868327541712819076148014131032319488522165159799148674 (-103741037827708530861567/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2464209248595056520042154873829088298706890931596700368587316073551473209370962693310312460094132231293442824449780723410023305964784384591216547224628283453551194889397273319588510163115763122647081674535628645731882268363187833094687020171829378 (-3247051347808693394491/847656250000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1503509104430605854702172904944092055464738094904600285958227714350186478682143270643036244400953010503204916467153423091736211256040270717306249687755089670882010074143106705209439854142938594132831875466460402471576643641160265823913785067651337 (-52423383002895931714193/13562500000000000000000:ℚ) true)))))
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266106982470080087806639502184249728735567987854069332398570167464359272508661041181990560341773625716511046279185008008754802797596350213261110486028914292267394606660291000591650935488842267403126274393396258600610130169282250924672863056429184 (-102203206872073556250193/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2553867006002519219579753645672673077889417690898017686989059340275405840972842442072622556878839670584219244547493779081235483297267474741471967028502531070862070927450201108258363443181650284716784891438167090475711453542893618789812575578439944 (-29927336125946281134343/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263721838916825263727209594265871238494946338239257210258927002557363550669017074557068327731059531658662123302778853390902524787977435288406613254002152970452787491775279525807355660954538111068644124066468792832312839064146112958450932142325890 (-103828729194993281293287/27125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3157661781834801133960553643287894530236532763503578587514961603697612552549556281949782203118879115217804958176550695088611665640532099586561894489291207941511330959687279034296674207219058228510392093238240551547081776562981949655798909886304386 (-103068428637017098132303/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1270497189405746774779477245696023049679980095653458790047302381687660569190516485398011109311609115704290293450167553948812904746479684098774098967670383834641658545008012991781079346301226695641112638903164130867277507503550190496946897568432258 (-4189558511329461457933/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2585623581020698167147587275428634101680100066016959778763814922658238521070877330647862667463893724944570980046278740670607727888293722311722360397679000636097116975048778319804417082322461771842434395941210962923096647465080289288797492407316610 (-29791886308015062829977/7750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1519318081055296717185888772638423365395206904638008819675520447991161529758222691452286477936595161015416576211178368077440680919860314953820060329207359440140175076421928205782110499007587502205995291263656343834701097315983326773600447878041730 (-208653581789351000519457/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3168968754746180759685061707500399959734795085110967929119428064946757711073921599416619452878758606767117059887611820918209408411144195453127705517096243054831267160576556205796186935927921796900405305731551576486359684963361284731986740559708290 (-51546133483125592335163/13562500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1692796895299217881888806755354697734547008391607456318255949641396764474362219410868299590708272509472917787331748842288574396197927285273589359315347631760085896047806933350649068988636281032711067170943247287919946124041935207295767027172388994 (-209418565807180547640563/54250000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1817247258046329880146304878935221069637725667191510031228283550944589125504271092840097794024699443139144151300765091452589525462411882639891221298608966747145508741285376386470835480927670458286245750840074129855424041790017998013832315059650835 (-209716345258742190000117/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2131654791751548654657448896748229334056828250449530417712646486491411782940511879850292513361097354024866399514945030013340106649960120064849173087298055997592344417861800752293229438485236551743636476308827152885504419311789728302364132953637139 (-102728568272250736213283/27125000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 141126129872795226087975493862418867640159965539500799437199900468685580747566544001371592254600395795222322186415491895425044244765390204202441517402817378465611065497449021167113437173555890482813347505447108523127699031167760916899269154922760 (-59816764486612133118057/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2138179756437298247207079111719961542844292270491359666793593956796358237339577600825922308727006341383885399488696489572458310029648453785462393105325619279637173980878311918649872553894708634660246744798943476705014954472715590993335130001850632 (-29909046695016983030399/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3036957019913770796095065155417414522857686643007631692716430284919217436191663773931795424855161946229278625980317668978387594191003076448915876437174835378060391386017780088073366787858769103342380474699582161377293849825969084204557983301701762 (-815109249333352595807/211914062500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 96719003081943565020794108670053095963783219985703622574271046531858833507512276414132786777864244076853222018447196069527732440701610849032053703263862504132230199100788352540609941069505228693405724801834758997276019363484140006959157519564929 (-20949921060297869911849/5425000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 378934066372366009421672475952885764861947735731828857030520985562862940272868682478821050586748200449216591799621078984479531726060593114311815945312243942113819301750622346805777083651893491407529351497415815260929279393025429137090625389052174 (-417330667417377918992533/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2264227186781879705655771551031807846736485099983020789001026985766064851613613572128933112197543518800523373397169566075084334093171221897133623816744232875779161590625259620064122570888657322916472428140797874974266798593353967483488987640791170 (-416630233951793221362393/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3014547047610636362044305918321838895351889607676641060152100170645035393454654270203084381672432357564404887918864489020788421222650352062701480804490321516779742421505195226476898174912419184258798494494877391707712376983994936539281096284913944 (-25931613488919794903999/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 412009319385440237607125018884582278269968021970935556653202823657297020836002768693767885138864814523444106195042448686541882881829737071248381254151216859482655518972218272433230931105272691938602261846111124257284133232404605351610646191530113 (-104284459638395157964281/27125000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 12 5898170050569032429661784102791589733943068841140921574882142839794502238548284175734285270057861668831870694872093796920375125834740203614142977953945427204805002026759454398289395840 (-83486120327424737371319/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2915047561369556328566720709534961906293657693239517493248131980775567824275609802338872203625727957493228771172604904654115529270183876226871011207911013527794099840189135155631848566855172231250755106034469444433019687441430715610001005828686096 (-25957340040856057891661/6781250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2878253848432896345374104503481499522844231637793789915127705581654100816269162490921366583040165982091411170342393070739700773749346623028970030840240543251990171618481793621868009296143939070705481861464684208660423711931711833306778128871645457 (-415590304426085298726543/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 4515816202576582053672944232910462536818137981865485308796348036630837122503541819866876010172325568359865836375922128160742205603071832700211273937619986207177817407845617864508698897 (-20747762562885103890001/5425000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 291866754431282034607783203131710359669384505809279940684705215605761859531975617114257845287322251400614783282749475792022108717643782982615701706034881440455772896366813058374452719147343307783605855273023389266880813081594809144091108536672526 (-4162680678120250707443/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778245676971376634628009914944715038382657395522901725376160889629393286822124535745531285211883723930281626108046845802134938176792369154548360650316862987010288300190839286820296452418602293857230939781843011060856360779139218813221920521629826 (-104699370478545455711723/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1351571935938455850737879414527122657138764240460786213437475868738624815749865141563316976978360442007884198449118812736862553547035860903657858391830763540940546836198136577507838551090079151140518394264875334724710679665710646799299579423641728 (-208739371868879729880257/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1750815679583676055740983472343113284547157025965584864333948641121574522600043299564861502330577586106043123423986709202639384646751008225475960329819289331405391281769839458229095894467463406190446878439523323739329190910785351970047904640540802 (-207721149410536686381211/54250000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1921193111755297704491962396280458933234988018481974407862561797976400976896878282900569943649374941094051415375015855917299767528698063037999170775544300255661743899255642769446188903793540978736986025887032266335439124268455384478683646718730508 (-20962097449689396542543/5425000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1597051839793956747613578473409746594808548311277283162414281656367977428482190378999672580552662517480143945429238403296478981272269903107639562131071682872865600167972300782901132904887754339834679798917767628551810363348871393607236248267006080 (-41890244741410531783987/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 274214071815899659583059546252393407349280534038046354994609900724494141763189516655753021316863209285842277230743927625692773104716937510449549200614485327634245024827669368091592158549818505689395313839977110313894776758465015817874193227583761 (-41448796126741054838597/10850000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 11 512862624058804825202957290875466033257201362795063329124191677579864094779127984738570992542799150581548462594592325707932408213579462349008477610167445760692705378564 (-29934351927371625236721/7750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1172245220943036651983407657411448156012170997430093326466015653499542753473587721559313335763157352850408576492098276229630003840380670053054039190712493005105031034633224280251908617249612272561858319729464268612679957062242085332826044234023195 (-419200881607577768636121/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 918410659660177140625702951322982881100510840834750379366732296914950658287778932912823697629063844178917792105473138984709923444983406792336538809392526299798790644158535437297983799964135786201706673878375374333701660029007235635324021249491227 (-209735905457030739684237/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2067919852094504681756500992773961567569400611291168989343651099157076880840082946697595462436610240368487742292722312608229977523263300186652783019708878467400902748761465321368325269967415561268363758738499758552577900081080635965368813309329537 (-6746357107109922013661/1750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 672565421545163053579560134803664471830863584763473631659601419416242813604480808122363884808955686438311584263460430219578971444631796487298880462177854103262026127715634425931735393563621552331079719896649252330331127654404819605143833077432605 (-104200055893460046420847/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1812566520289899525219696687685274003110063238259551877986911113353391928024182904356426317317073628180905370785510346936270826516741492378399266700085243598773938105469249518218946888094569193344889036794217971003246654676561230259327079001743646 (-416196349106189101512161/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2215420056060993783127446349855028714001300407226955504214509426049935263105786819445282537574324444304141262688034988878565596416972878600961327953579914619757824074057991555352491555872528941628069537164160688573974661436997064470692460556009757 (-416497317714779840550667/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 465487316075764179582390740961885256304017169453621366776146221047921407201484300905748822148629841445084724301710467819344089551017836055037346868260039935420156558899886102496458491408261982206834673706512395922326476488075623258026494094983454 (-26093104270121445404791/6781250000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2263020692920430202897258460806651371360253422271904457012270049987370432828920899239052177387552996620661350191251417064807279008921860914212913764878302334147259886428295459293221496331039072502766578011222663316554060475583422795602587069489282 (-7380812204664401442747/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115076921061947297904365002364472789646175527830148809614168356100652375845881903061848301637514342725993094571895266021803008419318070086496503901321023967038232129811742962057378851494859943594464285986872775895265359026000288609336024975622428 (-415248292829338952808229/108500000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1365898269135223975043064587897526412976308027134184902646039933121867256085152228882608382046338340317005676894119937018878763484882728484791597644768393042683635593850095184245148435580408507770681598972129735624497990524140181941788462352011547 (-208265152871578532314129/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1020697141511818503018325235545804371506304070184352426000194049564989236510248755212481027966069512141465173610231818964169895042782893265611590182927158912242322166825869116800529812123896639273134588241307462088060180825999805237508348449198210 (-2093762601896063215743/542500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1976208111819331457163366876735143694362688077922979845117101510578773343292705830471551861148795411757569337402566314611373832361713132556692434284430328980682327279471501092508643488668239682078316698453355606134723016286002658154901662921646210 (-13024791392757567784581/3390625000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1942554122037959362024917059116924478139780479005151806750983891469266498871570584818689906771779073562231561002069862552466397495313352298839912885176097861266053289296981445873016205760825971729260207938884396646706400937718760896892667093496091 (-59736786537750568842419/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1185045803040450304403027038796673322226468383182094307494008769389376675116373915145066266673076573543463523896482958296306897777271981650506903120211916923698164591802866998356254063616703217837346566012348621142894044438992468965952643123200283 (-209570141609353334974273/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1348510744281274231863865635349192621382008482975726370613004035687665301660559240916940868682742622921998744515595605753499779991000473867738385302408772427912902637138147670853401587611660886608773504598424242904972960759676061861337983325913372 (-209168872129608533332593/54250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 598024573795666145786543675857712999035703698803613456224145819273778440672904335920165395491197521869303770444030328701877816200306407316854161601421899062049717963156025680403664437178437699738954396981952620640572868058552274205540025347903771 (-419113482217569629416147/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1604009912854666833173240279327092925396418330135023450467954348271163226987548189970927798052098738788172306023794310412761627679234527235285510674413407035674600730041875892397626126405474590881321150753617470214853320287739935220478222199505180 (-208313959125917315788979/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 220757746172482236087588388227190665684654721625506696303614944055393722671018202236824169130239296003785948357546003428010729665347563610953983495617419083267931797649853414386618358021891037876436703013224833449810596595417327788706907302478115 (-25786102169861186243211/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294259298661217529217525633524216471922838647047629371474264646221397273542650921386913431930045961515310816682414413104956967957745153657249987842003623250005553465867921789285577384103541429990000911489325252832229773485523601894984506628518180 (-416206019537965880946809/108500000000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2100760812959830321589131699040285515299246379160914491496129945409814135711745388269849263741986984039563293680929150429437573811530256883512497905156522332933724530103767822445281310107927657454494986516255808289835592791906716880302915594645633 (-418906359721808039624283/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1642549786024006152187580096157839106572887478101878642595706326505525528278718023001517476581260503167285671340226589645570824725962023954686688728679576869412343115692603054164087354769834068961137518984049542081626592858063263643488206715703425 (-6700943465902181659217/1750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1392447203022117283504648330633402423320971085785511717891549731577176366087794712711610027423566564596078503679899920782713853514990201334068027863342185308631963259032346549803125510157421516483323801376107429509247699626398871402562968123093256 (-415709716582644715468309/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278316481553722495839485256671931764145680234857973691371769389901630226806115617072760516509858843787624538921505130237097650972920610886846134764280556752186426511499107560679709268452170962886598560872895196660336446677830859737295278297071744 (-204840260683284973129401/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 580054248852123426341519675594875094393121174548591380719856801962426862659551735250156035161420600511243852754415143047758186580965016818654395691754777185347807258528859765352223995441969203852482931897760327357494616105309914270364109656482056 (-20769786379358451302457/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2342040102144998786852867866514128334566450428777055911357873955082293182660284393362574606062401485647662324079027893660709331457899387398514930532085426157875209588178942282695841623088929368715691967152007651990711768008858533825745995877503242 (-41432266558848558360571/10850000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1267384372730572350927007022761202191596709357113657427591183666490129001740820733778302169996847559092662303586776342758199341553093191034720216223358972865686736400575349478270356705722198901292815965341905578774485235629194501330110183259603224 (-209630189025557688002157/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1209838366297564603263578803683845894538790380483755967803284998828247082601625032051101303237386942489737899720395088283402125434526254606763117427451840737494436440071855265964872472688954639097810136827433468693626135953629518941248330234401046 (-29973144159927675516203/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2591403030436533782506211413845384917311083056461003220161698837606134547816284882971280408748883976326964130458239330929992113162910354474909848627887213059593593411733220224562977036851671609615150127843783788694336254095555483275523939580932378 (-417654545014989165600601/108500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 624855674090181585271677197056430481021980001613739805005234273797099744126284848720249974375467022955361497348108730354234227286571930387073096958202287039435693966279860335630354411272756385394019065484676593537247597587162343766237046017229072 (-208439602193111683804637/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2315936883347852597482631220288924489524192787026509504667146552087718683409303444323199828802835476487616420720823231408438603454062037196447241918646335217548224629287744853608150920924194493649562364777270248386532523187516684187006250075091223 (-207866350719996399424737/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3024028104585456010289467581765434880070283218496858696159847873196598436987651158353260722044219893479472501021918679825370982587454662244829954826501711668395172600835545611655521103795278460131710944993806907061171202730970805200861578901774609 (-41632205174090312474823/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 529382626689306358267090090304660290025242390974675616973959062645510271467433221182249630303265047825326862821644893612413655414307095584575425337500435224578831492744979330254882822353844102311019530505009621622498305871155658016394248788685081 (-29819142234169382272373/7750000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2416506637999273146898600388029116609878689464257065973988816577533758766914178281665676440625682434201283590637273248042005636898871626831991834981398648688417440430769360539937118862602771663175862998855569403505429324388351261854952487376445719 (-2584443790624275353853/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1016373533231518184528619179601563956470974733499899266733199377772607541704119278415709764560091903448767767449914833541380910799256113603657482134373833061303806720212942090834712024757050965053159745666245473345941995428207176090402149810798873 (-208446552988477618164477/54250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1148127481584075620838569580758733033371584233649277774507374696544794819779909336309177629358840076472602799356443274514469543062978678662933277667235190190589889664668295203431615271378290705164332665513815422156607835249735856572485377517621528 (-419533670057129853368291/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1044425062495770537122452145775536251592399117433915094265102085604502066797019720979094790216829628059680904768499547016871580975689275507511079284719229422551865135677551242186822704833997555831560371821320996553436976060909931667851908506898710 (-209371448937153862804867/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1991749951115805570024465014527787371478645157796914276133746026053303457701044383651558068408269352730032878073762359548803446423509362544024729253072513772081440619417882916999849362867908514138879182690995760190682687542998113490277383384838412 (-208510776546051564148391/54250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1394805205672875750193023076823075858816451024871127852944731506698725519014974743955800638324868401677333110879583589293931392434990827068260430413154983348558468139580232503892810513974801911672957648417812764609718269060065903477194923050283280 (-209399118068007968849817/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1287401205072518898013650374708525329639019502644647919621029223464164076291223158152234150138505145947798917703453598899377922354685769067926674439295968731818832838001718077834704567849659072418915136345611769106954429553687738830792616015438097 (-209551141223708723884111/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1622129929512841534516248979242007036115495120890425819150837387749989809756819953758158511266755778559875419202295446071142842068232190546557666386288317846737680942698634536758297454208912488674391985785266902680580029671273419639807651515715873 (-418397389085925367098577/108500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 403237103601153646310692610486969081399586267418517437554242859791972319496557734856083943038744296397601960097273848167701719821610843951797977460585332912576148702935345382643808666529936537300349056519164628826999821519302857900055218209226882 (-209304622533262284164739/54250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 529839177302506972110183343782040696102988867605409367877957745209594021581334319505775605950581553747050028235296551513487452357992601811293006416902278067329434368060919925743695886484175931124616429923693705491200678212453382876706571478515842 (-209563953413990048877431/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1272371943338641143556812796466008781863574948708830793470773315598020213727592230381047198256155622255945731199691364415069745061990884909277105499357684581517283736990370408282885613066769036806501491731176902413799717664586824663489568489984130 (-2090266319460255002733/542500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 184159697784336701726827258834178600417460760985808526764754674561904855285997634549760844939222627301868678310220403231186881432562921462797742600516937704181862346505596257638907352940251283148940056834847512048097416537990430577736706550542466 (-25768218211951781708019/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269544745963581778302674405066295096913336041122963645822656124359029639099923943469522645704864175113297285131197625522006037283772955777457395908463686569377894638477719092281524972696820502996704560471369563807950513173411704107035635410764065 (-103996097156992690139159/27125000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1926632362200400044940521806992990259381166476833215801237817482485104684749268797550459788979314284664213032489323709133037330554818033394444194551513471049727517705010971384844657289122133409319866092202953477185270947836389064238736884743094547 (-418017121685040626745039/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 871622739153611006122011002197869997739314907053275242429690550784701346231315491915686945055847535420235317854601269919868992857413710011856127172502660128034113795774026473729718627185193472745302462380785370799688021704944982747159693481034019 (-104687391615051057841939/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2700815301540031097310236147852641780318993400888564507107113930495583762562901708915564410833838763932715428526868868248422743166796230414180276300368861554265243706205872132220325024542822287772711322999177813336088450626460074640974430559617317 (-74171227923248982653/19375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 133932201848453537046369716989757592780982104639328670965974122007671442534189720177779104352176918638475844692377805250223486812196052241720244075713910173323541511168574989914198277216206953743836728872256868171860149804053050764653530386428033 (-29815500738723196080077/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 935964468124047515902804398384685680638514080417918039586153936830567637906013930217647776466281576028531751112739070390517531777884992002884891738771803013290865307751422849431693258353542054864901682231574425734568021888918999250690346143109395 (-29973296895642000712001/7750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 413266448481489020804772341466299571730726026775004689037147936191377387593397126161749188794330641453734413471488927041061399333117857322867764483416895238383177272317973596272943919100321342104355994000809180869674830075337955891715186335498525 (-209046336463467849606419/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1061180037621195324096055383434392465597964395193597821432065516103543771156993066704585225003599749016991284480491841182619326121510665266578007109123687709875902609965948986338569430335743017371992510556430143493300139961761210241347878645252225 (-209093371935768413882013/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2096824861159234435937744393402095692490750368298557904197242835122330140357548913950221403945061571260982996115143377693908876091680748636372885665881785202708504188979168358713136027400741167559486346756534910483829055167033121995407222100017436 (-6515545213443767332011/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 831098610751862126767436204651992509446508481130514711781398541208789241600425331872964176956137266236139679926391455444796580672158516581012889115324707131044420609686232207437949782938659866537987961196430750440085264518062293199551913154396435 (-52353427336607846373359/13562500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 12 9855602677786019006140880840273174341855536158817233991729498012704407532756034159516756412554484186153674056591791567966917551568606793105285571760893426154685828483746381823689965843 (-10418467711588980620599/2712500000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤582) (j : Fin n) :
    Fin 582 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough544 : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough576 : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough582 : ∀ j : Fin 6,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  have packed : ∀ j : Fin 6,((model.core.support (supportIndex 576 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h544 : j.val<544
  · let offset : Fin 32 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough544 offset
    rwa [atIndex] at valid
  by_cases h576 : j.val<576
  · let offset : Fin 32 := ⟨j.val-544,by omega⟩
    have atIndex : supportIndex 544 (by decide) offset=j := by
      apply Fin.ext
      change 544+(j.val-544)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h582 : j.val<582
  · let offset : Fin 6 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough582 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 685373817721989209132166481981200606088383740485503647749677749295916803561378873170014759737693368441103190554793359939345289446922366704274553726175744377514792053704093930145230182632265720038308930874590549901879969453651139215167657827676416 (-2387505378728667815717/620000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2524032902895520668969716311180357965991605266432390952495309630952809840000339964712335564134919260111950709851907988109599604494558670271114204569112609779404333662570060403580402079612065180228075974437225602095465048985388310736588720200864002 (-413708526172997490859313/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 1637909032527744357703965093999635828833752957717185440860077433742167533753818718385156684405458594382863961112652338652346622491720888986039361190139715703163230437635 (-104546845129668434584169/27125000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 271038351801446205287713689478933976406412154196397541883727338960391771179777175165069808886791339470637708453110488099577609488260541395559726456528137849717952750109202639985926668142064590693529177960612623981466101897030154390303362930524416 (-208506698283505056262307/54250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 656424476780053038145729235865290078971904428957889613799441394639999298759752170822109405193219633316096362123716102422927145221388183678490809121776797761831912892625709198072084627763712487908229655159139901169573143664521133772329173924528387 (-3694106743747486056501/968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 7231827935173462419284172361000340645794722869867029254300686640565169763162292056696381257389420158124446003006348499911734395022143700418977818788413093013728331417417352842536226945 (-14965779287321720359831/3875000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 12 5217239646126100509418048970795977996349197653953217022491388988663769544778492492142758131034631725673807944840214828465533236209450696852485239303637372896463996460135793109301018881 (-208631796644221506190921/54250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 16 723819947985298157256058349361282923536536786119771233361894220039064829105302528580399057155250567517197441978963880550822636002311042433221464395105349751888717556631202860008437891779944036820442621700929597024572220073089082828914764393066626 (-417332352656947781168061/108500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3152379438104322830560555957213800916815086981269351202635281060070503977449331078825936059216972313885436457186810686216837620931326526592271743013978646028616910541629524262678788898833099086034991952268994475242465771677726602371125789882769537 (-25663645134453028765217/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2556773713309696125540360645776041680713670943464231092952811508332479371123544995797748997907938323775033006264133507253225268312225285255944630993510117284962833519641691386028769797535540152686965323757146306584446367490907156114896444564259075 (-6548654348337953018157/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3192118538041256726757168305979026600418971231978804322058272686902238306993895859098969398869288668992777581688434846254803468300837661398810430075578067585554945389335524006410680705129494928868763209714681467549721895519003925844120355541905537 (-52381933026565238501247/13562500000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 686892119398970238701683730993328762514606812519919432516774983395749571753102696074406471505382855265145726469064376725172025035237456862138475808205261636599587606492830163679181116227456706159306632482114691936486631436503984290630103865946242 (-25999839408638992106737/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3167276667943043769047077256345806656311078464407578260390007044111233811960310733282935106192727592194120965724145395112296077211109323464614273682639975173481309101773987363649744804741036342493781850633719427779393100716517659492006576857989250 (-205217148227374317843153/54250000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3118028354298469626784645599610227900952184990789864724875238542864656303370417601609786569454764065680662473110051188062956725465701123529062244843040584280054543494506704029568322032676645405797846294775939416618389975683048242731982963465834625 (-921764394470488560227/242187500000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1432261370215283959500387485097324020954637538060113913117425549070261415042248481157076711302042349699829906601017525209271230246121836269860036237685974351677067090439876071540199684573658273051879926610208001534826173988358048120103686643904770 (-104687991273339333622923/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2410251050677839332800683195904266442243582895705613250302588601549915180204570827966215012805225864766651713218232021369113700500746970282334536867561450173319330492333864959619511759717861809895188554650808393991330223072437420795957770587398273 (-26004109744935680724243/6781250000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1456598424736452251788801891893616957667563074452919937704059993523487763120287037708272095303677778766560790976263077881025505095705089362134696035532851681554885579072588780774259901509903686098727168830726892144367737597633153902971830625714433 (-20823119513515338814457/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2919188007628404426743966974480062148516578518148102009748615482827333683077580211221370060007287621934942250818870423143871085091317781810653098813783976089183249285694131599864338144374190703760702680384035154874214045942204866346117902804283521 (-14719333637957344786077/3875000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 582 40 4 :=
  .split 1 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 704777635533944604668566412233168406056861216571194313323923967529559803032102058550715412473078235221283325701244240658598485452354396579501294319445275757700938152716108857500247748163302353868327541712819076148014131032319488522165159799148674 (-103741037827708530861567/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2464209248595056520042154873829088298706890931596700368587316073551473209370962693310312460094132231293442824449780723410023305964784384591216547224628283453551194889397273319588510163115763122647081674535628645731882268363187833094687020171829378 (-3247051347808693394491/847656250000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 16 1503509104430605854702172904944092055464738094904600285958227714350186478682143270643036244400953010503204916467153423091736211256040270717306249687755089670882010074143106705209439854142938594132831875466460402471576643641160265823913785067651337 (-52423383002895931714193/13562500000000000000000:ℚ) true)

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree9 packedTree16

private theorem packedTree17OK : packedTree17.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 582 40 4 :=
  .split 1 false packedTree6 packedTree17

private theorem packedTree18OK : packedTree18.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3266106982470080087806639502184249728735567987854069332398570167464359272508661041181990560341773625716511046279185008008754802797596350213261110486028914292267394606660291000591650935488842267403126274393396258600610130169282250924672863056429184 (-102203206872073556250193/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2553867006002519219579753645672673077889417690898017686989059340275405840972842442072622556878839670584219244547493779081235483297267474741471967028502531070862070927450201108258363443181650284716784891438167090475711453542893618789812575578439944 (-29927336125946281134343/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3263721838916825263727209594265871238494946338239257210258927002557363550669017074557068327731059531658662123302778853390902524787977435288406613254002152970452787491775279525807355660954538111068644124066468792832312839064146112958450932142325890 (-103828729194993281293287/27125000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3157661781834801133960553643287894530236532763503578587514961603697612552549556281949782203118879115217804958176550695088611665640532099586561894489291207941511330959687279034296674207219058228510392093238240551547081776562981949655798909886304386 (-103068428637017098132303/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1270497189405746774779477245696023049679980095653458790047302381687660569190516485398011109311609115704290293450167553948812904746479684098774098967670383834641658545008012991781079346301226695641112638903164130867277507503550190496946897568432258 (-4189558511329461457933/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2585623581020698167147587275428634101680100066016959778763814922658238521070877330647862667463893724944570980046278740670607727888293722311722360397679000636097116975048778319804417082322461771842434395941210962923096647465080289288797492407316610 (-29791886308015062829977/7750000000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1519318081055296717185888772638423365395206904638008819675520447991161529758222691452286477936595161015416576211178368077440680919860314953820060329207359440140175076421928205782110499007587502205995291263656343834701097315983326773600447878041730 (-208653581789351000519457/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3168968754746180759685061707500399959734795085110967929119428064946757711073921599416619452878758606767117059887611820918209408411144195453127705517096243054831267160576556205796186935927921796900405305731551576486359684963361284731986740559708290 (-51546133483125592335163/13562500000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 16 1692796895299217881888806755354697734547008391607456318255949641396764474362219410868299590708272509472917787331748842288574396197927285273589359315347631760085896047806933350649068988636281032711067170943247287919946124041935207295767027172388994 (-209418565807180547640563/54250000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 582 40 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1817247258046329880146304878935221069637725667191510031228283550944589125504271092840097794024699443139144151300765091452589525462411882639891221298608966747145508741285376386470835480927670458286245750840074129855424041790017998013832315059650835 (-209716345258742190000117/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2131654791751548654657448896748229334056828250449530417712646486491411782940511879850292513361097354024866399514945030013340106649960120064849173087298055997592344417861800752293229438485236551743636476308827152885504419311789728302364132953637139 (-102728568272250736213283/27125000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 141126129872795226087975493862418867640159965539500799437199900468685580747566544001371592254600395795222322186415491895425044244765390204202441517402817378465611065497449021167113437173555890482813347505447108523127699031167760916899269154922760 (-59816764486612133118057/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2138179756437298247207079111719961542844292270491359666793593956796358237339577600825922308727006341383885399488696489572458310029648453785462393105325619279637173980878311918649872553894708634660246744798943476705014954472715590993335130001850632 (-29909046695016983030399/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3036957019913770796095065155417414522857686643007631692716430284919217436191663773931795424855161946229278625980317668978387594191003076448915876437174835378060391386017780088073366787858769103342380474699582161377293849825969084204557983301701762 (-815109249333352595807/211914062500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 96719003081943565020794108670053095963783219985703622574271046531858833507512276414132786777864244076853222018447196069527732440701610849032053703263862504132230199100788352540609941069505228693405724801834758997276019363484140006959157519564929 (-20949921060297869911849/5425000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 378934066372366009421672475952885764861947735731828857030520985562862940272868682478821050586748200449216591799621078984479531726060593114311815945312243942113819301750622346805777083651893491407529351497415815260929279393025429137090625389052174 (-417330667417377918992533/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2264227186781879705655771551031807846736485099983020789001026985766064851613613572128933112197543518800523373397169566075084334093171221897133623816744232875779161590625259620064122570888657322916472428140797874974266798593353967483488987640791170 (-416630233951793221362393/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3014547047610636362044305918321838895351889607676641060152100170645035393454654270203084381672432357564404887918864489020788421222650352062701480804490321516779742421505195226476898174912419184258798494494877391707712376983994936539281096284913944 (-25931613488919794903999/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 412009319385440237607125018884582278269968021970935556653202823657297020836002768693767885138864814523444106195042448686541882881829737071248381254151216859482655518972218272433230931105272691938602261846111124257284133232404605351610646191530113 (-104284459638395157964281/27125000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 12 5898170050569032429661784102791589733943068841140921574882142839794502238548284175734285270057861668831870694872093796920375125834740203614142977953945427204805002026759454398289395840 (-83486120327424737371319/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2915047561369556328566720709534961906293657693239517493248131980775567824275609802338872203625727957493228771172604904654115529270183876226871011207911013527794099840189135155631848566855172231250755106034469444433019687441430715610001005828686096 (-25957340040856057891661/6781250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2878253848432896345374104503481499522844231637793789915127705581654100816269162490921366583040165982091411170342393070739700773749346623028970030840240543251990171618481793621868009296143939070705481861464684208660423711931711833306778128871645457 (-415590304426085298726543/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 4515816202576582053672944232910462536818137981865485308796348036630837122503541819866876010172325568359865836375922128160742205603071832700211273937619986207177817407845617864508698897 (-20747762562885103890001/5425000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 582 40 4 :=
  .split 1 true packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 582 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 291866754431282034607783203131710359669384505809279940684705215605761859531975617114257845287322251400614783282749475792022108717643782982615701706034881440455772896366813058374452719147343307783605855273023389266880813081594809144091108536672526 (-4162680678120250707443/1085000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778245676971376634628009914944715038382657395522901725376160889629393286822124535745531285211883723930281626108046845802134938176792369154548360650316862987010288300190839286820296452418602293857230939781843011060856360779139218813221920521629826 (-104699370478545455711723/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1351571935938455850737879414527122657138764240460786213437475868738624815749865141563316976978360442007884198449118812736862553547035860903657858391830763540940546836198136577507838551090079151140518394264875334724710679665710646799299579423641728 (-208739371868879729880257/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1750815679583676055740983472343113284547157025965584864333948641121574522600043299564861502330577586106043123423986709202639384646751008225475960329819289331405391281769839458229095894467463406190446878439523323739329190910785351970047904640540802 (-207721149410536686381211/54250000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 582 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1921193111755297704491962396280458933234988018481974407862561797976400976896878282900569943649374941094051415375015855917299767528698063037999170775544300255661743899255642769446188903793540978736986025887032266335439124268455384478683646718730508 (-20962097449689396542543/5425000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1597051839793956747613578473409746594808548311277283162414281656367977428482190378999672580552662517480143945429238403296478981272269903107639562131071682872865600167972300782901132904887754339834679798917767628551810363348871393607236248267006080 (-41890244741410531783987/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 274214071815899659583059546252393407349280534038046354994609900724494141763189516655753021316863209285842277230743927625692773104716937510449549200614485327634245024827669368091592158549818505689395313839977110313894776758465015817874193227583761 (-41448796126741054838597/10850000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 582 40 4 :=
  .split 1 false packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree32 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 11 512862624058804825202957290875466033257201362795063329124191677579864094779127984738570992542799150581548462594592325707932408213579462349008477610167445760692705378564 (-29934351927371625236721/7750000000000000000000:ℚ) true)

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 582 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1172245220943036651983407657411448156012170997430093326466015653499542753473587721559313335763157352850408576492098276229630003840380670053054039190712493005105031034633224280251908617249612272561858319729464268612679957062242085332826044234023195 (-419200881607577768636121/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 918410659660177140625702951322982881100510840834750379366732296914950658287778932912823697629063844178917792105473138984709923444983406792336538809392526299798790644158535437297983799964135786201706673878375374333701660029007235635324021249491227 (-209735905457030739684237/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2067919852094504681756500992773961567569400611291168989343651099157076880840082946697595462436610240368487742292722312608229977523263300186652783019708878467400902748761465321368325269967415561268363758738499758552577900081080635965368813309329537 (-6746357107109922013661/1750000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 672565421545163053579560134803664471830863584763473631659601419416242813604480808122363884808955686438311584263460430219578971444631796487298880462177854103262026127715634425931735393563621552331079719896649252330331127654404819605143833077432605 (-104200055893460046420847/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1812566520289899525219696687685274003110063238259551877986911113353391928024182904356426317317073628180905370785510346936270826516741492378399266700085243598773938105469249518218946888094569193344889036794217971003246654676561230259327079001743646 (-416196349106189101512161/108500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2215420056060993783127446349855028714001300407226955504214509426049935263105786819445282537574324444304141262688034988878565596416972878600961327953579914619757824074057991555352491555872528941628069537164160688573974661436997064470692460556009757 (-416497317714779840550667/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 465487316075764179582390740961885256304017169453621366776146221047921407201484300905748822148629841445084724301710467819344089551017836055037346868260039935420156558899886102496458491408261982206834673706512395922326476488075623258026494094983454 (-26093104270121445404791/6781250000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 582 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2263020692920430202897258460806651371360253422271904457012270049987370432828920899239052177387552996620661350191251417064807279008921860914212913764878302334147259886428295459293221496331039072502766578011222663316554060475583422795602587069489282 (-7380812204664401442747/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1115076921061947297904365002364472789646175527830148809614168356100652375845881903061848301637514342725993094571895266021803008419318070086496503901321023967038232129811742962057378851494859943594464285986872775895265359026000288609336024975622428 (-415248292829338952808229/108500000000000000000000:ℚ) true))

private theorem packedTree41OK : packedTree41.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 582 40 4 :=
  .split 1 true packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 582 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1365898269135223975043064587897526412976308027134184902646039933121867256085152228882608382046338340317005676894119937018878763484882728484791597644768393042683635593850095184245148435580408507770681598972129735624497990524140181941788462352011547 (-208265152871578532314129/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1020697141511818503018325235545804371506304070184352426000194049564989236510248755212481027966069512141465173610231818964169895042782893265611590182927158912242322166825869116800529812123896639273134588241307462088060180825999805237508348449198210 (-2093762601896063215743/542500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1976208111819331457163366876735143694362688077922979845117101510578773343292705830471551861148795411757569337402566314611373832361713132556692434284430328980682327279471501092508643488668239682078316698453355606134723016286002658154901662921646210 (-13024791392757567784581/3390625000000000000000:ℚ) true))

private theorem packedTree44OK : packedTree44.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 582 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1942554122037959362024917059116924478139780479005151806750983891469266498871570584818689906771779073562231561002069862552466397495313352298839912885176097861266053289296981445873016205760825971729260207938884396646706400937718760896892667093496091 (-59736786537750568842419/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1185045803040450304403027038796673322226468383182094307494008769389376675116373915145066266673076573543463523896482958296306897777271981650506903120211916923698164591802866998356254063616703217837346566012348621142894044438992468965952643123200283 (-209570141609353334974273/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1348510744281274231863865635349192621382008482975726370613004035687665301660559240916940868682742622921998744515595605753499779991000473867738385302408772427912902637138147670853401587611660886608773504598424242904972960759676061861337983325913372 (-209168872129608533332593/54250000000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 582 40 4 :=
  .split 1 true packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 598024573795666145786543675857712999035703698803613456224145819273778440672904335920165395491197521869303770444030328701877816200306407316854161601421899062049717963156025680403664437178437699738954396981952620640572868058552274205540025347903771 (-419113482217569629416147/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1604009912854666833173240279327092925396418330135023450467954348271163226987548189970927798052098738788172306023794310412761627679234527235285510674413407035674600730041875892397626126405474590881321150753617470214853320287739935220478222199505180 (-208313959125917315788979/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 220757746172482236087588388227190665684654721625506696303614944055393722671018202236824169130239296003785948357546003428010729665347563610953983495617419083267931797649853414386618358021891037876436703013224833449810596595417327788706907302478115 (-25786102169861186243211/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2294259298661217529217525633524216471922838647047629371474264646221397273542650921386913431930045961515310816682414413104956967957745153657249987842003623250005553465867921789285577384103541429990000911489325252832229773485523601894984506628518180 (-416206019537965880946809/108500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 582 40 4 :=
  .split 1 false packedTree27 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 582 40 4 :=
  .split 0 false packedTree18 packedTree51

private theorem packedTree52OK : packedTree52.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 582 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2100760812959830321589131699040285515299246379160914491496129945409814135711745388269849263741986984039563293680929150429437573811530256883512497905156522332933724530103767822445281310107927657454494986516255808289835592791906716880302915594645633 (-418906359721808039624283/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1642549786024006152187580096157839106572887478101878642595706326505525528278718023001517476581260503167285671340226589645570824725962023954686688728679576869412343115692603054164087354769834068961137518984049542081626592858063263643488206715703425 (-6700943465902181659217/1750000000000000000000:ℚ) true))

private theorem packedTree53OK : packedTree53.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 582 40 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1392447203022117283504648330633402423320971085785511717891549731577176366087794712711610027423566564596078503679899920782713853514990201334068027863342185308631963259032346549803125510157421516483323801376107429509247699626398871402562968123093256 (-415709716582644715468309/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278316481553722495839485256671931764145680234857973691371769389901630226806115617072760516509858843787624538921505130237097650972920610886846134764280556752186426511499107560679709268452170962886598560872895196660336446677830859737295278297071744 (-204840260683284973129401/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 580054248852123426341519675594875094393121174548591380719856801962426862659551735250156035161420600511243852754415143047758186580965016818654395691754777185347807258528859765352223995441969203852482931897760327357494616105309914270364109656482056 (-20769786379358451302457/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2342040102144998786852867866514128334566450428777055911357873955082293182660284393362574606062401485647662324079027893660709331457899387398514930532085426157875209588178942282695841623088929368715691967152007651990711768008858533825745995877503242 (-41432266558848558360571/10850000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1267384372730572350927007022761202191596709357113657427591183666490129001740820733778302169996847559092662303586776342758199341553093191034720216223358972865686736400575349478270356705722198901292815965341905578774485235629194501330110183259603224 (-209630189025557688002157/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1209838366297564603263578803683845894538790380483755967803284998828247082601625032051101303237386942489737899720395088283402125434526254606763117427451840737494436440071855265964872472688954639097810136827433468693626135953629518941248330234401046 (-29973144159927675516203/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2591403030436533782506211413845384917311083056461003220161698837606134547816284882971280408748883976326964130458239330929992113162910354474909848627887213059593593411733220224562977036851671609615150127843783788694336254095555483275523939580932378 (-417654545014989165600601/108500000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 624855674090181585271677197056430481021980001613739805005234273797099744126284848720249974375467022955361497348108730354234227286571930387073096958202287039435693966279860335630354411272756385394019065484676593537247597587162343766237046017229072 (-208439602193111683804637/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2315936883347852597482631220288924489524192787026509504667146552087718683409303444323199828802835476487616420720823231408438603454062037196447241918646335217548224629287744853608150920924194493649562364777270248386532523187516684187006250075091223 (-207866350719996399424737/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3024028104585456010289467581765434880070283218496858696159847873196598436987651158353260722044219893479472501021918679825370982587454662244829954826501711668395172600835545611655521103795278460131710944993806907061171202730970805200861578901774609 (-41632205174090312474823/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 529382626689306358267090090304660290025242390974675616973959062645510271467433221182249630303265047825326862821644893612413655414307095584575425337500435224578831492744979330254882822353844102311019530505009621622498305871155658016394248788685081 (-29819142234169382272373/7750000000000000000000:ℚ) true)))

private theorem packedTree56OK : packedTree56.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 582 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2416506637999273146898600388029116609878689464257065973988816577533758766914178281665676440625682434201283590637273248042005636898871626831991834981398648688417440430769360539937118862602771663175862998855569403505429324388351261854952487376445719 (-2584443790624275353853/678125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1016373533231518184528619179601563956470974733499899266733199377772607541704119278415709764560091903448767767449914833541380910799256113603657482134373833061303806720212942090834712024757050965053159745666245473345941995428207176090402149810798873 (-208446552988477618164477/54250000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 582 40 4 :=
  .split 1 true packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1148127481584075620838569580758733033371584233649277774507374696544794819779909336309177629358840076472602799356443274514469543062978678662933277667235190190589889664668295203431615271378290705164332665513815422156607835249735856572485377517621528 (-419533670057129853368291/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1044425062495770537122452145775536251592399117433915094265102085604502066797019720979094790216829628059680904768499547016871580975689275507511079284719229422551865135677551242186822704833997555831560371821320996553436976060909931667851908506898710 (-209371448937153862804867/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1991749951115805570024465014527787371478645157796914276133746026053303457701044383651558068408269352730032878073762359548803446423509362544024729253072513772081440619417882916999849362867908514138879182690995760190682687542998113490277383384838412 (-208510776546051564148391/54250000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1394805205672875750193023076823075858816451024871127852944731506698725519014974743955800638324868401677333110879583589293931392434990827068260430413154983348558468139580232503892810513974801911672957648417812764609718269060065903477194923050283280 (-209399118068007968849817/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1287401205072518898013650374708525329639019502644647919621029223464164076291223158152234150138505145947798917703453598899377922354685769067926674439295968731818832838001718077834704567849659072418915136345611769106954429553687738830792616015438097 (-209551141223708723884111/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1622129929512841534516248979242007036115495120890425819150837387749989809756819953758158511266755778559875419202295446071142842068232190546557666386288317846737680942698634536758297454208912488674391985785266902680580029671273419639807651515715873 (-418397389085925367098577/108500000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 582 40 4 :=
  .split 1 false packedTree54 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 16 403237103601153646310692610486969081399586267418517437554242859791972319496557734856083943038744296397601960097273848167701719821610843951797977460585332912576148702935345382643808666529936537300349056519164628826999821519302857900055218209226882 (-209304622533262284164739/54250000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 582 40 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 529839177302506972110183343782040696102988867605409367877957745209594021581334319505775605950581553747050028235296551513487452357992601811293006416902278067329434368060919925743695886484175931124616429923693705491200678212453382876706571478515842 (-209563953413990048877431/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1272371943338641143556812796466008781863574948708830793470773315598020213727592230381047198256155622255945731199691364415069745061990884909277105499357684581517283736990370408282885613066769036806501491731176902413799717664586824663489568489984130 (-2090266319460255002733/542500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 184159697784336701726827258834178600417460760985808526764754674561904855285997634549760844939222627301868678310220403231186881432562921462797742600516937704181862346505596257638907352940251283148940056834847512048097416537990430577736706550542466 (-25768218211951781708019/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2269544745963581778302674405066295096913336041122963645822656124359029639099923943469522645704864175113297285131197625522006037283772955777457395908463686569377894638477719092281524972696820502996704560471369563807950513173411704107035635410764065 (-103996097156992690139159/27125000000000000000000:ℚ) true)))

private theorem packedTree66OK : packedTree66.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 582 40 4 :=
  .split 1 false packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree64 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 16 1926632362200400044940521806992990259381166476833215801237817482485104684749268797550459788979314284664213032489323709133037330554818033394444194551513471049727517705010971384844657289122133409319866092202953477185270947836389064238736884743094547 (-418017121685040626745039/108500000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 871622739153611006122011002197869997739314907053275242429690550784701346231315491915686945055847535420235317854601269919868992857413710011856127172502660128034113795774026473729718627185193472745302462380785370799688021704944982747159693481034019 (-104687391615051057841939/27125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2700815301540031097310236147852641780318993400888564507107113930495583762562901708915564410833838763932715428526868868248422743166796230414180276300368861554265243706205872132220325024542822287772711322999177813336088450626460074640974430559617317 (-74171227923248982653/19375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 133932201848453537046369716989757592780982104639328670965974122007671442534189720177779104352176918638475844692377805250223486812196052241720244075713910173323541511168574989914198277216206953743836728872256868171860149804053050764653530386428033 (-29815500738723196080077/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 935964468124047515902804398384685680638514080417918039586153936830567637906013930217647776466281576028531751112739070390517531777884992002884891738771803013290865307751422849431693258353542054864901682231574425734568021888918999250690346143109395 (-29973296895642000712001/7750000000000000000000:ℚ) true))

private theorem packedTree70OK : packedTree70.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 582 40 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 413266448481489020804772341466299571730726026775004689037147936191377387593397126161749188794330641453734413471488927041061399333117857322867764483416895238383177272317973596272943919100321342104355994000809180869674830075337955891715186335498525 (-209046336463467849606419/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1061180037621195324096055383434392465597964395193597821432065516103543771156993066704585225003599749016991284480491841182619326121510665266578007109123687709875902609965948986338569430335743017371992510556430143493300139961761210241347878645252225 (-209093371935768413882013/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2096824861159234435937744393402095692490750368298557904197242835122330140357548913950221403945061571260982996115143377693908876091680748636372885665881785202708504188979168358713136027400741167559486346756534910483829055167033121995407222100017436 (-6515545213443767332011/1695312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 831098610751862126767436204651992509446508481130514711781398541208789241600425331872964176956137266236139679926391455444796580672158516581012889115324707131044420609686232207437949782938659866537987961196430750440085264518062293199551913154396435 (-52353427336607846373359/13562500000000000000000:ℚ) true))

private theorem packedTree71OK : packedTree71.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree72 : ClippedChartTree 582 40 4 :=
  .split 2 false packedTree70 packedTree71

private theorem packedTree72OK : packedTree72.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree70OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 582 40 4 :=
  .split 1 false packedTree69 packedTree72

private theorem packedTree73OK : packedTree73.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 582 40 4 :=
  .leaf (decodeClippedLeaf 12 9855602677786019006140880840273174341855536158817233991729498012704407532756034159516756412554484186153674056591791567966917551568606793105285571760893426154685828483746381823689965843 (-10418467711588980620599/2712500000000000000000:ℚ) true)

private theorem packedTree74OK : packedTree74.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 582 40 4 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 582 40 4 :=
  .split 0 true packedTree68 packedTree75

private theorem packedTree76OK : packedTree76.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree75OK⟩

private def packedTree77 : ClippedChartTree 582 40 4 :=
  .split 0 false packedTree53 packedTree76

private theorem packedTree77OK : packedTree77.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 582 40 4 :=
  .split 1 true packedTree52 packedTree77

private theorem packedTree78OK : packedTree78.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree77OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree78 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree78OK

private theorem numeric310Collision37S4Grouped4Support16Fast (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision37S4Grouped4Support16Fast (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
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
  apply numeric310Collision37S4Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision37S4Grouped4Support16Fast

#print axioms solution
