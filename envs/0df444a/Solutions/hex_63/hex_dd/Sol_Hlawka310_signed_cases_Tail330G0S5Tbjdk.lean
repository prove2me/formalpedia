-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S5Tbjdk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T17:46:03.87378+00:00
-- url     : https://prove2.me/submissions/2927f3c2-f784-4269-9983-5223d6781278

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

private def gridExponents310SharedP100211D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230390978102, 10230390978105), (10462450851236, 10462450851239), (10696166146869, 10696166146872),
  (10931523701419, 10931523701422), (11168510648712, 11168510648715), (11407114409036, 11407114409039), (11647322678743, 11647322678746),
  (11889123420380, 11889123420383), (12132504853299, 12132504853302), (12377455444720, 12377455444723), (12623963901229, 12623963901232),
  (12872019160674, 12872019160677), (13121610384436, 13121610384439), (13372726950062, 13372726950065), (13625358444230, 13625358444233),
  (13879494656021, 13879494656024), (14135125570506, 14135125570509), (14392241362596, 14392241362599), (14650832391172, 14650832391175),
  (14910889193451, 14910889193454), (15172402479604, 15172402479607), (15435363127588, 15435363127591), (15699762178197, 15699762178200),
  (15965590830307, 15965590830310), (16232840436323, 16232840436326), (16501502497797, 16501502497800), (16771568661222, 16771568661225),
  (17043030713995, 17043030713998), (17315880580525, 17315880580528), (17590110318498, 17590110318501), (17865712115279, 17865712115282),
  (18142678284448, 18142678284451), (18421001262461, 18421001262464), (18700673605443, 18700673605446), (18981687986084, 18981687986087),
  (19264037190654, 19264037190657), (19547714116120, 19547714116123), (19832711767369, 19832711767372), (20119023254519, 20119023254522),
  (20406641790331, 20406641790334), (20695560687705, 20695560687708), (20985773357257, 20985773357260), (21277273304985, 21277273304988),
  (21570054130008, 21570054130011), (21864109522374, 21864109522377), (22159433260949, 22159433260952), (22456019211367, 22456019211370),
  (22753861324047, 22753861324050), (23052953632274, 23052953632277), (23353290250338, 23353290250341), (23654865371732, 23654865371735),
  (23957673267408, 23957673267411), (24261708284078, 24261708284081), (24566964842576, 24566964842579), (24873437436267, 24873437436270),
  (25181120629493, 25181120629496), (25490009056082, 25490009056085), (25800097417888, 25800097417891), (26111380483374, 26111380483377),
  (26423853086245, 26423853086248), (26737510124110, 26737510124113), (27052346557186, 27052346557189), (27368357407036, 27368357407039),
  (27685537755350, 27685537755353)
]

private def supportGrid310SharedP100211D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP100211D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP100211D32000N64 : supportGrid310SharedP100211D32000N64.Valid (100211/68211:ℚ) (100211/68211:ℚ) := by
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

private def supportWords : Array ℕ := #[881403395258398664296609583759918907170678615453552291824612523774162313642931750654861634670536799665001529620573950344491358811753657888668368876689245498032146835602983147746615294124705401961642533664061972736802354680943712000144471559035768853899741371329620213343319340060822642140215178644423046609857823966528331641620016997959713155581940046201735872815798322885066482306225001855359305220746251818247205,
  559789082322185479068103213598268379912674865423651625480425147895436531905342795874102013054428626072002721648582452138359600469473061329855599598214514280085568532745780767100505795206827709122898707882668168933238712242060723160630343412887698186633614336359494954152070525820357598951867604579474491642121906920518465007192573665284614256674216297026680088254343622497793364158067632303056148088482180512079052,
  1082624862194575343932752626661754604948332412841689154958286406559453300792391258992039937277300114174963895304919420315073982969705822752761145050835884233323585812237414942814280390351949415402583429317502135412326045470450100628208769569923988753337435740577793192958088861152661156191705930470759765604790929683104985549353060362397916659738102360459333903152186064616018014435509420567332340070864820007487803,
  1100476825253961584705063821234379195191901576138548238249012001560041457635384466006730296092909345422846690280891870889375027374274214187014137114180479741867471493349712416107595130594489702747876472909410053701322794560773199034003149543709187611429708352328981691596952987013035604928928295521813372039387992480451334275159350175773741499854361744518219714098732408538088192457675398634308727786798414486294803,
  1056718204235876551342870058194784461248757483269323080356729622336420538372098054357961994473480224552474191924320217702692103936641102330641547810879441904320470268357819944948936964805334384219570086294892457875138858769148322753020969087303019001481954191396452218285366629093577378043551400383719210869253641613571452620592697965624042221769657817920242731223533649045023592256738731783606792770496541100774706,
  1104504575004260347622064018509447334518147690747032867980231112658132071453489725841679455756266687516748922078565322611286465039702747107698234032653138616391107096144489673545084765648547224186956966766777185852063876190956845210272404884785922046646135448988264858634685274893586559502919307553468151670191693385800285159278876883897260460904765557225806684250390269360334338245454414393945862494721624923702013,
  681738405400823755471277121070612038028291347266160779305650605229261096311443929882418840727601369855609539700764481844169770926717959202021998367635751418490206524770307749903051166643330034022534630536264505405995401767742675622985081302709017145822370708324146016896981154991596774827309288819338875115285128210291198712251108093435484498325037773407654620866316710154094551475849083408037144729374263504271229,
  869204064535151462418116903659613333750107097890921921824518609082387004859163434578931133682311801165418732336229194661822819801510964410391809166726941450726231350215863361512160317136310045662291663877651051648615629423820906241177502649110172150404997141166326535045357460052697010703737821197742124009835462936291321364630676065427841530462097623029353736973616368857107079795367580515361294395160558591324093,
  609874686934083470205273455513834900662610179801946403659981145322108914265260204667511227659636433569120881336174180429003531089116591514612338532912101498241530133869092088851403798393212881913404505324647189626340802220075871943084210307644180608492119683545293484320420984997531931300948134099460510193496721856744458373419472987752685388308337006870591629775183408265480974989108388172206667907527312585015003,
  1036234998664965947801136811595118454480529040877033837412956407001022146102676598516424284082507005140536713076684434427847151260022011208802305365476872134622660550597720452084395969003549286075049328329157149846696971161094488769491272321367530547848525872144532929938304476726696159287853842419031170773870191534149873525321388565547429155804538262935663249470155649162657677895363663085288118684776703837803029,
  1043295467842104468676074977621151041819368712946663443538782914902409672072083134595026537913866734468275988068043454454251337862461271140790878067146313990277181452573512504325850083866977975517754195301994074592913245231823923331443672211787442410952668490881026904000177390570146824098572893888496102143601832336502682058931069070408092144924841701913905406605484695697947061846398836070314220605613509747110732,
  834736349045228895259783193101757831829841395857168704266317989101976321909988793719756315413872317692585681082765361105132349135031830188578460120109847844533115115648449975514874464128733611395254111783875934145497530774816537743482922407327922741343248512685529248741019011911851321681715030489410721002605343560702414764216311419760884490530969447428554687555829672223915470845689686750294384413300733084690048,
  834471356450679083489236248963065314480117497615036880512165973461945923513790993568059355992566752240475262684089836632541006891108890551482380661854621158075192213918306428307110623149258073732214721802103854240051576382107152254932804783506813498324685733316015538323195585424915831821333409271730176994656175808567627079512731490281546565080168862325167227086308398912358145955834255687474451024793197577309515,
  153274396525660107158867437802121554980358138050940585911979253770882062658736239135920633822130056907339691320402419377224952489984816229645035107304047051456144286698439117855395930051340682581047616350638230386348598156556378267047362862840168177417442252721108537658576307276616397]

private def model : ClippedChartReplay 64 219 17 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100211D32000N64 (by decide) (100211/68211:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3831827532469/5000000000000:ℚ),(15094459/50000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(26462279/100000000:ℚ),(25404689/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(15094459/50000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(531930466171/625000000000:ℚ),(31815373/100000000:ℚ),(2323563/20000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972738138447/10000000000000:ℚ),(26433091/50000000:ℚ),(9991361/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(25404689/50000000:ℚ),(26462279/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2610738916569/5000000000000:ℚ),(45848993/100000000:ℚ),(45848993/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70008995227/80000000000:ℚ),(16021029/50000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168195176917/10000000000000:ℚ),(53147781/100000000:ℚ),(664141/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(249519287773/312500000000:ℚ),(21170389/50000000:ℚ),(2323563/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(6586391/100000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(25404689/50000000:ℚ),(9038909/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3316316031201/5000000000000:ℚ),(10124787/25000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(9038909/25000000:ℚ),(25404689/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 219 17 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3279932954115068412198661748317431740896831312757967920732562829285306003089775790667441537061969170895181795175174260301237588285393911719441014602564717810150057559064097785000615453010379028821657810229017745892417071756363119129288515807265024 (-133914013519171308529086837/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938838370995237410996119695671839556992934914582817206064968361472798698926917521848850381145653326009371138675928457987967818533664143689303202923698472243569321303499918332421375977058515341272207809430807654226926798368263084002707893259321473 (-132928538889111195857550441/35231500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3301155030065757412136025486775940901226066640186433598890253391615917743272798663163684618209677943084471906782449128248846470040233865985913229900969592702940893242261933992057787346899924733821255346011901109723530808374870937933850538140651649 (-133955874115465688493536343/35231500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2329014865264446176776308912614929610388933819417781711196131446749575435210294187477503229951081963114986550532218176312605546143428166250931755631303855728463319661289975025629539529742471250312330463446413699627944601490522545585936549477073152 (-1469887726951882398657997971/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2018269660345692533844401361695379800609000876178407083047237657194182679310399372010898057067490354511694266127757556891478731627706446619151320573934507817516700181987896154124178861494434200633562760531272887569656001150839849418563548197871745 (-91140095699920550672336529/24221656250000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1931084329758533418980959964245412760464719143490145175807080771591810869516264329155134613885897659391621958030268063189530204368308157602848916723683173177697142213864948272561987525078039563455903839152758734770379892473542601226507861383037191 (-66872438983255432887637881/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1403919313478436242646723731556373642505906378541932697442519036930537198435491074799913379078333731203111431063409911189936362312384735561033817332532208630480246213491568647583520352915154931709202529066959791256093493125073568652647048325558536 (-66864543663998183975792967/17615750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278523893268288791910991400516500274219878967978751812537837599438996873270026595465016464501553278764177259559884687060210376926597979517649892322512195910957339366303283234729378349718632306774759665653009414942607692501058017460834324169715975 (-13303753739785192165176909/3523150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1948443932302045576211109375261196895074303837593204862344365801516326776318872817677028381170272066648610773537627815497769103579196992027663092502923609262799673313500375176906448831167565162459391585977142223304298085657686882448111087203238151 (-1470616539024004446366926769/387546500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2631538981419949394168861150438051626734334015959761492588091472937544339239912368966342450493114410954665367419958918710837690562104616774886806307616384606109720778943315082622924706500970090633165583444909789391169934114017475843873172561502472 (-1471672359360586136991884667/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152879301416237489461010564535263338364951434475192856699328777352931397191071556200714805475265438764146106788149362143784004502811089083520621422908963696450727327888074788295066379390866014062266525992473818276168481341404236921108654026924296 (-1470551635474206065732259093/387546500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2526884859552939565355064327962913298416996552954604146637969792482233683973104446808604818576054181369372063517962547805061332035478927873414416603657472849997617348940556609666407334014417061238343142556123601598905644160095481060490922339315968 (-133922767651253544944663559/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1561836154147927437130957746245474680082952106259674210676757733916107438666566209130077277674826692399635646119042080929543905226029084076622737305459226146898525213532254971082262978579554190474637195996600517159018263864399043031783895292494080 (-368192712554028727138473333/96886625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2658638339060732144390495441496848034061333726830521600349776279664037926705185552514266972473755833503982135630320146667666238437095731685947743677182911967980572735348546864454348189588469851285248466610233264900671013456133004775287966212276480 (-16670828909363410290699519/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563248444814198086129115850775598227470775588052340789172544315402846263439746147205522660323012604625596072767060160734789034269583235176507524394933419097162730861267227192032057293263916144979512964336977478225570286502368255984172062582030592 (-66855493886725064734672413/17615750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1021534654543360767558242233329250798015294274783844260178502788227203194093758864242792875643043325873587719102457488474031315342384046692036512766009530972881434414415868330690408856391770893531720218103197330331237182477493995770305436123705474 (-8340590414052827798571273/2201968750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2426177733385429829098299612874590524610394789398805648778950334710720311418761814477972568054365800300746544937512912496680791395934918011730857961158730411661743208563673022689146803334172608821783162088867222028233456059767437565714107490398464 (-92239142147921846216070603/24221656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1638733884530133497842053600468865638199379856978241855764243760701341584406896724252053417272127001662907711207583052973776404351736166855724734254794419436047920953169778263020982430607039841178934562192448093747965719657358274932655801555644672 (-1474575327184879492657603071/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 950825362493494570452642914531937965792471230555191777666899901335411803289177956348790604550663557774174845415632499637948930871303753740388226802183859595124975450266704741610713452096072838255247407911373223576875750185197198066379752842272897 (-737276845201388412065234811/193773250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1862695610919034674844372609042543639701626655382619707480982313737468176812687777027038450891752368288793281453190034612677286905732023518820406695868474902030101043804431984882421698053099564265615307820344863021907880738750208868304841608409351 (-2676330997553586296151/704630000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1033658771785944680625459672103531916030362635073185450532661033112740720015251168835295136262674901283294140695033518977893802952252801570457355809381427752259605012533761992865352575316870753574018836557684139011724331660913704408381375984296199 (-293156469050865025624289769/77509300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1312731897931911845401860268947985561040036189782162338727119489588221358419385718092106988519992645546184122602648156949053137801519751117822713291875503844041453057070779033678066966882600535691526632395116942774097060737827357574528274551202055 (-8352377012009599837931427/2201968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 797564306620173767621448596997422919276941270644865616860962347713598313413415177009812965729616043437026529498055007312032835465622434286407193122245797920140631477790384970151833296238846630084613735027165702643973491283248473855489824861282568 (-334315332982883393367/88078750000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1557525699567972683548028038286092127959593651888311547126542725934963124135587342363670301835878885766717281163988447964655129108282226252825557583869909382972752222017470260848444236750240215775932335324077919902066111578133516614487376524214535 (-369886844821202508589193289/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1101916578748335236931693589675730955577512242429449495732453215083004516170488294346422170538791474917936962756792178150297552175736688110652652715807367472548188852931738539154978351262437119134008423793596961335355311771097998851953757153628423 (-1473431966063209998771434061/387546500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 913519071994238290127238980324843313219614950553237936890691892549949475853741520114619696324247072267244747985400378216169521726436216219752297378891816661850622386944587753586678509075834649606384009255639929880939631575099927613436600361017608 (-368947729356427182132303387/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 482846684196894453573363847880785206561228536661535199130873244418012381452953787198027813403176505998165859997448606181224071397408661165495601621840508707708590179702409686316484284059286082402740857405828606588498675087888466425963066788622600 (-1463477430974448525820878657/387546500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2893999947765240160927520903527363157618206227028442936304729683097220364056807374818551182962822778670793368711357806272064767392898499883812957971840814989944668962216021624628507418222268199968204277938809807737143012879418611332494732064878852 (-2681943253701000495873/704630000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284267788622793569807909067319543530371267769940716697359736675865662189693107367085824517041202532754563164959970768752911773892383871014724995108519651064228827791951248499227682105649904433226045781081881338694798859445530467459096986104799361 (-13327061585701246977354879/3523150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709799383064150546999825135134484119053528703280688596810710970005162124477535174319651086585720278682225413980500879126021621294250582434544555532260932020088314197288661584314728450329514316583112620617376726173134917691305784131937170295550212 (-1477498171079018906858218719/387546500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2539335787643528910431206597321867420352252502722738585214011107430654808129363060675920745787213188484734984669418393921425550249343299656570315838441602082902123288207258606918256534332185827481436294871800719154479782579587980103430194662916366 (-33206286813023967490971801/8807875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2429090796143862487083947913265606563498234677935236393031627050683464904784996179047923947268915148544583959357044628701794430702501977438222039545285388599588623038976080456329134267982012061948299291008652249223566338968372579770603090520756487 (-1335279953029385328003/352315000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399030136827734083608561464139577872835891663542131833545685684549988467630127652052929240533451190064847408900854045640817978481475326585006916077774537916087300610769408003420270429264392320981009608778965414179860162703544781527861751670399240 (-6699325842295194672447483/1761575000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2022214936947721946032976065959506655843387398824900978815848406062392012913890440539762449055127497904919803514131417458124377152434526071775795211821325904799091901916938504671432465197686037330506367233386501987766403015105745002720025923817728 (-33582167090598436125348369/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1603259526808585126864526406186425172323695045871683003526347634911355832359776123902788231164390375486633113994518288057879820792093971494975500977161619688596002767088201268431309378150696398999050391835525547292693129645288020272775814671876359 (-2652465159466618930532079/704630000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1380104057133572266054639401422422775183152232464060322657304600743268952712924586398847829083978011597336760079988337853240492947124228432716899671489422164175847461991324366934041420130530075194178251611606954877354156175865957611695564246012176 (-33341213068239834863086533/8807875000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2566326034688767323613838197459412798552323524704076743054410657188056476364986274809661205936332242317793853003306033355633454005293447325542182859145917244815141250133918026714672315606157187126057101095004529423112166793306674649933692606361856 (-66853710839328668994571587/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1768746647613905382352593492537670158690750947602055780335450319412193713124984992020327189689369293512592690627572291591474440653604806741959283831231816639693646642998387820708917061253130583363885843512755976316956565128179710532563793261351168 (-1472686204562668983564065691/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1470233706796818906674851469405701654875120549263848490933792908288023132405281220168789984767512106974570285762040428048738486611138741605821536588306388755289873687757262539183259316444378874236792780552538638364446721079263828524634819410702465 (-147179809727193802762682133/38754650000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1341798788675158604308101727016897552807669714394542526964434040405472132291661070552779896972978207512785803032927271074183865674847447686001176007563258557787408202535054101140551889842507319275530968614479417768218052344553614186195008986411271 (-67250534282340176315140533/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1085558402575529680879158196823751454632291106988270706812616245328741568070229892068008189204269456263925427302066459276140298963603879564980665894079824854442131956846072746396950838522304879597217158686753028583060949319224764505056612504817928 (-14781910750553578642167/3875465000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25003/8000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤219) (j : Fin n) :
    Fin 219 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough219 : ∀ j : Fin 27,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 27,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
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
  by_cases h219 : j.val<219
  · let offset : Fin 27 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough219 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3279932954115068412198661748317431740896831312757967920732562829285306003089775790667441537061969170895181795175174260301237588285393911719441014602564717810150057559064097785000615453010379028821657810229017745892417071756363119129288515807265024 (-133914013519171308529086837/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938838370995237410996119695671839556992934914582817206064968361472798698926917521848850381145653326009371138675928457987967818533664143689303202923698472243569321303499918332421375977058515341272207809430807654226926798368263084002707893259321473 (-132928538889111195857550441/35231500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 219 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3301155030065757412136025486775940901226066640186433598890253391615917743272798663163684618209677943084471906782449128248846470040233865985913229900969592702940893242261933992057787346899924733821255346011901109723530808374870937933850538140651649 (-133955874115465688493536343/35231500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2329014865264446176776308912614929610388933819417781711196131446749575435210294187477503229951081963114986550532218176312605546143428166250931755631303855728463319661289975025629539529742471250312330463446413699627944601490522545585936549477073152 (-1469887726951882398657997971/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2018269660345692533844401361695379800609000876178407083047237657194182679310399372010898057067490354511694266127757556891478731627706446619151320573934507817516700181987896154124178861494434200633562760531272887569656001150839849418563548197871745 (-91140095699920550672336529/24221656250000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 219 17 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1931084329758533418980959964245412760464719143490145175807080771591810869516264329155134613885897659391621958030268063189530204368308157602848916723683173177697142213864948272561987525078039563455903839152758734770379892473542601226507861383037191 (-66872438983255432887637881/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1403919313478436242646723731556373642505906378541932697442519036930537198435491074799913379078333731203111431063409911189936362312384735561033817332532208630480246213491568647583520352915154931709202529066959791256093493125073568652647048325558536 (-66864543663998183975792967/17615750000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3278523893268288791910991400516500274219878967978751812537837599438996873270026595465016464501553278764177259559884687060210376926597979517649892322512195910957339366303283234729378349718632306774759665653009414942607692501058017460834324169715975 (-13303753739785192165176909/3523150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1948443932302045576211109375261196895074303837593204862344365801516326776318872817677028381170272066648610773537627815497769103579196992027663092502923609262799673313500375176906448831167565162459391585977142223304298085657686882448111087203238151 (-1470616539024004446366926769/387546500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2631538981419949394168861150438051626734334015959761492588091472937544339239912368966342450493114410954665367419958918710837690562104616774886806307616384606109720778943315082622924706500970090633165583444909789391169934114017475843873172561502472 (-1471672359360586136991884667/387546500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1152879301416237489461010564535263338364951434475192856699328777352931397191071556200714805475265438764146106788149362143784004502811089083520621422908963696450727327888074788295066379390866014062266525992473818276168481341404236921108654026924296 (-1470551635474206065732259093/387546500000000000000000000:ℚ) true)))

private theorem packedTree4OK : packedTree4.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 219 17 4 :=
  .split 2 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 219 17 4 :=
  .split 0 false packedTree2 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 219 17 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2526884859552939565355064327962913298416996552954604146637969792482233683973104446808604818576054181369372063517962547805061332035478927873414416603657472849997617348940556609666407334014417061238343142556123601598905644160095481060490922339315968 (-133922767651253544944663559/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1561836154147927437130957746245474680082952106259674210676757733916107438666566209130077277674826692399635646119042080929543905226029084076622737305459226146898525213532254971082262978579554190474637195996600517159018263864399043031783895292494080 (-368192712554028727138473333/96886625000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2658638339060732144390495441496848034061333726830521600349776279664037926705185552514266972473755833503982135630320146667666238437095731685947743677182911967980572735348546864454348189588469851285248466610233264900671013456133004775287966212276480 (-16670828909363410290699519/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1563248444814198086129115850775598227470775588052340789172544315402846263439746147205522660323012604625596072767060160734789034269583235176507524394933419097162730861267227192032057293263916144979512964336977478225570286502368255984172062582030592 (-66855493886725064734672413/17615750000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 219 17 4 :=
  .leaf (decodeClippedLeaf 16 1021534654543360767558242233329250798015294274783844260178502788227203194093758864242792875643043325873587719102457488474031315342384046692036512766009530972881434414415868330690408856391770893531720218103197330331237182477493995770305436123705474 (-8340590414052827798571273/2201968750000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 219 17 4 :=
  .split 0 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2426177733385429829098299612874590524610394789398805648778950334710720311418761814477972568054365800300746544937512912496680791395934918011730857961158730411661743208563673022689146803334172608821783162088867222028233456059767437565714107490398464 (-92239142147921846216070603/24221656250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1638733884530133497842053600468865638199379856978241855764243760701341584406896724252053417272127001662907711207583052973776404351736166855724734254794419436047920953169778263020982430607039841178934562192448093747965719657358274932655801555644672 (-1474575327184879492657603071/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 950825362493494570452642914531937965792471230555191777666899901335411803289177956348790604550663557774174845415632499637948930871303753740388226802183859595124975450266704741610713452096072838255247407911373223576875750185197198066379752842272897 (-737276845201388412065234811/193773250000000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 219 17 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1862695610919034674844372609042543639701626655382619707480982313737468176812687777027038450891752368288793281453190034612677286905732023518820406695868474902030101043804431984882421698053099564265615307820344863021907880738750208868304841608409351 (-2676330997553586296151/704630000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1033658771785944680625459672103531916030362635073185450532661033112740720015251168835295136262674901283294140695033518977893802952252801570457355809381427752259605012533761992865352575316870753574018836557684139011724331660913704408381375984296199 (-293156469050865025624289769/77509300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1312731897931911845401860268947985561040036189782162338727119489588221358419385718092106988519992645546184122602648156949053137801519751117822713291875503844041453057070779033678066966882600535691526632395116942774097060737827357574528274551202055 (-8352377012009599837931427/2201968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 797564306620173767621448596997422919276941270644865616860962347713598313413415177009812965729616043437026529498055007312032835465622434286407193122245797920140631477790384970151833296238846630084613735027165702643973491283248473855489824861282568 (-334315332982883393367/88078750000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1557525699567972683548028038286092127959593651888311547126542725934963124135587342363670301835878885766717281163988447964655129108282226252825557583869909382972752222017470260848444236750240215775932335324077919902066111578133516614487376524214535 (-369886844821202508589193289/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1101916578748335236931693589675730955577512242429449495732453215083004516170488294346422170538791474917936962756792178150297552175736688110652652715807367472548188852931738539154978351262437119134008423793596961335355311771097998851953757153628423 (-1473431966063209998771434061/387546500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 913519071994238290127238980324843313219614950553237936890691892549949475853741520114619696324247072267244747985400378216169521726436216219752297378891816661850622386944587753586678509075834649606384009255639929880939631575099927613436600361017608 (-368947729356427182132303387/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 482846684196894453573363847880785206561228536661535199130873244418012381452953787198027813403176505998165859997448606181224071397408661165495601621840508707708590179702409686316484284059286082402740857405828606588498675087888466425963066788622600 (-1463477430974448525820878657/387546500000000000000000000:ℚ) true)))

private theorem packedTree13OK : packedTree13.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 219 17 4 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 219 17 4 :=
  .split 0 false packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 219 17 4 :=
  .split 1 false packedTree6 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 219 17 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2893999947765240160927520903527363157618206227028442936304729683097220364056807374818551182962822778670793368711357806272064767392898499883812957971840814989944668962216021624628507418222268199968204277938809807737143012879418611332494732064878852 (-2681943253701000495873/704630000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3284267788622793569807909067319543530371267769940716697359736675865662189693107367085824517041202532754563164959970768752911773892383871014724995108519651064228827791951248499227682105649904433226045781081881338694798859445530467459096986104799361 (-13327061585701246977354879/3523150000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709799383064150546999825135134484119053528703280688596810710970005162124477535174319651086585720278682225413980500879126021621294250582434544555532260932020088314197288661584314728450329514316583112620617376726173134917691305784131937170295550212 (-1477498171079018906858218719/387546500000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 219 17 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2539335787643528910431206597321867420352252502722738585214011107430654808129363060675920745787213188484734984669418393921425550249343299656570315838441602082902123288207258606918256534332185827481436294871800719154479782579587980103430194662916366 (-33206286813023967490971801/8807875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2429090796143862487083947913265606563498234677935236393031627050683464904784996179047923947268915148544583959357044628701794430702501977438222039545285388599588623038976080456329134267982012061948299291008652249223566338968372579770603090520756487 (-1335279953029385328003/352315000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2399030136827734083608561464139577872835891663542131833545685684549988467630127652052929240533451190064847408900854045640817978481475326585006916077774537916087300610769408003420270429264392320981009608778965414179860162703544781527861751670399240 (-6699325842295194672447483/1761575000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 219 17 4 :=
  .split 0 false packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2022214936947721946032976065959506655843387398824900978815848406062392012913890440539762449055127497904919803514131417458124377152434526071775795211821325904799091901916938504671432465197686037330506367233386501987766403015105745002720025923817728 (-33582167090598436125348369/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1603259526808585126864526406186425172323695045871683003526347634911355832359776123902788231164390375486633113994518288057879820792093971494975500977161619688596002767088201268431309378150696398999050391835525547292693129645288020272775814671876359 (-2652465159466618930532079/704630000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1380104057133572266054639401422422775183152232464060322657304600743268952712924586398847829083978011597336760079988337853240492947124228432716899671489422164175847461991324366934041420130530075194178251611606954877354156175865957611695564246012176 (-33341213068239834863086533/8807875000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2566326034688767323613838197459412798552323524704076743054410657188056476364986274809661205936332242317793853003306033355633454005293447325542182859145917244815141250133918026714672315606157187126057101095004529423112166793306674649933692606361856 (-66853710839328668994571587/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1768746647613905382352593492537670158690750947602055780335450319412193713124984992020327189689369293512592690627572291591474440653604806741959283831231816639693646642998387820708917061253130583363885843512755976316956565128179710532563793261351168 (-1472686204562668983564065691/387546500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1470233706796818906674851469405701654875120549263848490933792908288023132405281220168789984767512106974570285762040428048738486611138741605821536588306388755289873687757262539183259316444378874236792780552538638364446721079263828524634819410702465 (-147179809727193802762682133/38754650000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 219 17 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1341798788675158604308101727016897552807669714394542526964434040405472132291661070552779896972978207512785803032927271074183865674847447686001176007563258557787408202535054101140551889842507319275530968614479417768218052344553614186195008986411271 (-67250534282340176315140533/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1085558402575529680879158196823751454632291106988270706812616245328741568070229892068008189204269456263925427302066459276140298963603879564980665894079824854442131956846072746396950838522304879597217158686753028583060949319224764505056612504817928 (-14781910750553578642167/3875465000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 219 17 4 :=
  .split 0 false packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 219 17 4 :=
  .split 2 true packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 219 17 4 :=
  .split 1 false packedTree19 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 219 17 4 :=
  .split 1 true packedTree16 packedTree25

private theorem packedTree26OK : packedTree26.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree25OK⟩

private theorem tree_checked : tree.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  rw [show tree=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S5CompactSplitPartTbjdkGrouped4Support16 (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25003/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25003/8000:ℚ) (100211/32000:ℚ) (100211/68211:ℚ) supportGrid310SharedP100211D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100211D32000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S5CompactSplitPartTbjdkGrouped4Support16

#print axioms solution
