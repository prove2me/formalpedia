-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S4Tbjdk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T15:38:53.918156+00:00
-- url     : https://prove2.me/submissions/1ff1791a-a580-4bf0-ad2c-94d074d29ce1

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

private def gridExponents310SharedP25003D8000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115094073983, 10115094073986), (10230608703418, 10230608703421), (10346542172227, 10346542172230),
  (10462892784408, 10462892784411), (10579658863645, 10579658863648), (10696838752936, 10696838752939), (10814430814224, 10814430814227),
  (10932433428045, 10932433428048), (11050844993180, 11050844993183), (11169663926317, 11169663926320), (11288888661722, 11288888661725),
  (11408517650921, 11408517650924), (11528549362386, 11528549362389), (11648982281229, 11648982281232), (11769814908906, 11769814908909),
  (11891045762930, 11891045762933), (12012673376586, 12012673376589), (12134696298654, 12134696298657), (12257113093144, 12257113093147),
  (12379922339029, 12379922339032), (12503122629995, 12503122629998), (12626712574183, 12626712574186), (12750690793952, 12750690793955),
  (12875055925634, 12875055925637), (12999806619309, 12999806619312), (13124941538568, 13124941538571), (13250459360300, 13250459360303),
  (13376358774467, 13376358774470), (13502638483895, 13502638483898), (13629297204069, 13629297204072), (13756333662924, 13756333662927),
  (13883746600653, 13883746600656), (14011534769508, 14011534769511), (14139696933612, 14139696933615), (14268231868775, 14268231868778),
  (14397138362309, 14397138362312), (14526415212854, 14526415212857), (14656061230202, 14656061230205), (14786075235126, 14786075235129),
  (14916456059215, 14916456059218), (15047202544712, 15047202544715), (15178313544351, 15178313544354), (15309787921202, 15309787921205),
  (15441624548521, 15441624548524), (15573822309596, 15573822309599), (15706380097599, 15706380097602), (15839296815450, 15839296815453),
  (15972571375664, 15972571375667), (16106202700226, 16106202700229), (16240189720443, 16240189720446), (16374531376822, 16374531376825),
  (16509226618932, 16509226618935), (16644274405280, 16644274405283), (16779673703187, 16779673703190), (16915423488662, 16915423488665),
  (17051522746285, 17051522746288), (17187970469087, 17187970469090), (17324765658435, 17324765658438), (17461907323917, 17461907323920),
  (17599394483235, 17599394483238), (17737226162089, 17737226162092), (17875401394077, 17875401394080), (18013919220584, 18013919220587),
  (18152778690682, 18152778690685), (18291978861028, 18291978861031), (18431518795762, 18431518795765), (18571397566414, 18571397566417),
  (18711614251804, 18711614251807), (18852167937949, 18852167937952), (18993057717972, 18993057717975), (19134282692008, 19134282692011),
  (19275841967117, 19275841967120), (19417734657198, 19417734657201), (19559959882898, 19559959882901), (19702516771531, 19702516771534),
  (19845404456995, 19845404456998), (19988622079687, 19988622079690), (20132168786426, 20132168786429), (20276043730375, 20276043730378),
  (20420246070958, 20420246070961), (20564774973789, 20564774973792), (20709629610595, 20709629610598), (20854809159142, 20854809159145),
  (21000312803162, 21000312803165), (21146139732285, 21146139732288), (21292289141965, 21292289141968), (21438760233413, 21438760233416),
  (21585552213528, 21585552213531), (21732664294832, 21732664294835), (21880095695404, 21880095695407), (22027845638814, 22027845638817),
  (22175913354060, 22175913354063), (22324298075508, 22324298075511), (22472999042827, 22472999042830), (22622015500929, 22622015500932),
  (22771346699914, 22771346699917), (22920991895003, 22920991895006), (23070950346490, 23070950346493), (23221221319677, 23221221319680),
  (23371804084823, 23371804084826), (23522697917086, 23522697917089), (23673902096473, 23673902096476), (23825415907781, 23825415907784),
  (23977238640548, 23977238640551), (24129369589003, 24129369589006), (24281808052009, 24281808052012), (24434553333019, 24434553333022),
  (24587604740024, 24587604740027), (24740961585503, 24740961585506), (24894623186377, 24894623186380), (25048588863962, 25048588863965),
  (25202857943920, 25202857943923), (25357429756217, 25357429756220), (25512303635073, 25512303635076), (25667478918921, 25667478918924),
  (25822954950363, 25822954950366), (25978731076125, 25978731076128), (26134806647016, 26134806647019), (26291181017884, 26291181017887),
  (26447853547576, 26447853547579), (26604823598898, 26604823598901), (26762090538573, 26762090538576), (26919653737202, 26919653737205),
  (27077512569226, 27077512569229), (27235666412884, 27235666412887), (27394114650180, 27394114650183), (27552856666842, 27552856666845),
  (27711891852285, 27711891852288)
]

private def supportGrid310SharedP25003D8000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP25003D8000N128[i.val]!⟩

private theorem supportGridValid310SharedP25003D8000N128 : supportGrid310SharedP25003D8000N128.Valid (25003/17003:ℚ) (25003/17003:ℚ) := by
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

private def supportWords : Array ℕ := #[886288777032441315096479037407108159721263225384562806521070544765948967357545736165780333717301829661916056524206127671598633570501726268701612307458119717241088719328342722159327769276657857438592792716585152200621198937794324139126133688397191292375380596600206304546220353446614164564718637105539489013429743075235896679563816537193403293096398787966926821029235587784258625478140152825960037498068173889407029,
  906515990858959560932964667399678152660671495829678587548367999203304224624987340326562055670888867040994817030087051670281331554726333791743708265158491089077214349891751726744405298158529995168326073746604844679149354050578008904625841576709632880153500583364187610604586797095677141475933060534477791190107289155536470895616712479614675932073202929767852994882669834171079196266559360022525749303864372737672666,
  926479348191724363182153450423793807240689118625638678024126253716066926450103926928448497623951350380128038247829148923071646164502801658107290130944118577198391992776500690547628758275404009876413274304883661363889126448550980358924094331049096255601248303949963134895605634560047458583563222497328843578635181789422508389857390390654390157252718471376378052006605541757454161301534117188446266792518008827769983,
  897505602824884198162434399469918522271294310750441197008521683723665093531199555871690930574434065400603922071196617623384849609724921391606851504961198745127762878652017282946022693278093573098023161785346860790792931200531376019852658557332521121876569033697968122079353688188858368778942840001899208256568639186925285909887556486819346007306844670253206816833224336988107515428438873559726725334785633416113553,
  1032903981493418934864191395548951446189218384579579211869830725208311114247110480326937938368005806887770614064282673122968965415161764906265775308053266225797585692106301563716067308377407735333244249987826767769441665304090834470777931850479174520986612265999833471993823111474149765846682886495932641918545516708105166290554857503195916581437279776042375541738996344364093341042403274839057106300490563387986269,
  1104065173377452360973586651760841345969838553053534431060833320109608269222998883056526525275780604617373604812550182330134030851627684401586602073600988647290693194257563446372790514894089367632417865937929352642786594225627035970034526980171993494008313581669865748298006054446800509565345173522270324235621106102689092543559642099132249471310472652338447446878312459301109055186047458574800059557548626408051321,
  770146048759186317015088667207239962915128941301310632370367504061440719969711245011896852751270523084357744052416148595059072342546602221900662176782072045201523978269062892373972984888151018352260342667497025908452283106686689493602555952231324167033050434309907138583604256258669807397937504626594694831122440017277074825830762371986625225725593425094273507253597830311869778640918169795110705334785074485694163,
  578721455566853034670655271227188247960215212595048287959632302828085106267533853922808673534020688335888754326896046260878987173922505838413172069719369516384469193740518526665884913055087579172583675180593398838932983671911193720551181222199817224442626138283613939974044760154036874335430004437949538674905290451458325862758485457814949969235829462961588510902444343093887826835736346275610185515658556863629675,
  916931455822861895109161786504193644393202469904119829780917978830871499257525400437923915015065356382567294313820019932055577497499888547753427741836224985845206159705032912508025023167860667243191833172056124446519122378944967141034181143510671711087110945980469115888852716395304864816750723289607650595762366767748382247961061394048850287444076733340644579350587794245919952462919140067665291866297919985468391,
  820108349017642419927784184500573402047705348225619608763411226344801566025627095201824481180586877184322438849151578365410400175379497912092141015393610491232984802314429420508595124555535815625308196886394007617467421678589155798735168196227384797685891442483184284045639440318929954458256003908893903031199873560074419303876849657886168037020440779944995367107377807773038743443944592901222669236170186343881507,
  673132043964115048183308313400559763338259418070381793918584954396187118554698539384627102512336071470769788006242641264757268033745634393971429566667126141642165443751713843614456640045339925040500847202716672891199333324404271112820510656147976118334004035746757752854454588945293280259310376700054676835684599874832270557537952800052902208822129339271316908991111133905840980976203235123995782618863934570156787,
  400328817913835297966475252900350899864094782929738568333082723063631584009237603970613259884701252731086706909957319805956864846553110286376643779304420936908785713275376299321414652119164515917756652248036554280435173419477141981134987510605469886647361073732416213790901586079655096811081686673717720433055554079515220763210617004791196980647651916472888661293763022804373752304297118878184008267753818804428516,
  1077712558690247536388502506438110280117313334080777349686046926623805404397433289112279439248754694704979169244120338964294907073505913470938141608606077128240445028257229237347794580524592088862304229026463712760887187335795223722603365683182706549142370125641552731651359248975928894051505256333283888720459164714200551310675380879783500123086001059089355778064346401482531157345002508171857940320067201532636798,
  18615296099816504220424948854501449287004597958803247960484791293592825511154691796800368331233502502506]

private def model : ClippedChartReplay 128 212 16 4 where
  core := ⟨⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP25003D8000N128 (by decide) (25003/17003:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7660430845511/10000000000000:ℚ),(6052561/20000000:ℚ),(6052561/20000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7108359/100000000:ℚ),(7108359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2055585446163/2500000000000:ℚ),(42661523/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(6632587/25000000:ℚ),(12712489/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1786438028427/2500000000000:ℚ),(6052561/20000000:ℚ),(2027819/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4253920974369/5000000000000:ℚ),(15948399/50000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(871555810339/1250000000000:ℚ),(26456701/50000000:ℚ),(10046597/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6303017374997/10000000000000:ℚ),(12712489/25000000:ℚ),(6632587/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5223214024997/10000000000000:ℚ),(45888841/100000000:ℚ),(45888841/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2187283221163/2500000000000:ℚ),(32125701/100000000:ℚ),(1571147/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(143375191681/200000000000:ℚ),(10639469/20000000:ℚ),(335561/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(498901678607/625000000000:ℚ),(424051/1000000:ℚ),(1168059/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(42661523/100000000:ℚ),(1656467/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8222341795511/10000000000000:ℚ),(1656467/25000000:ℚ),(42661523/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909527545497/5000000000000:ℚ),(12712489/25000000:ℚ),(18104797/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657768340927/2500000000000:ℚ),(2027819/5000000:ℚ),(2027819/5000000:ℚ)⟩⟩]
  capPower := ![![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(66229399833/5000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4076585532277/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(4076585532277/10000000000000:ℚ),(4076585532277/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(115090746659/1000000000000:ℚ),(115090746659/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 212 16 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3219046480826638346178743591769656315901108797421360404527845003899941816621103595454837703191949759657173350781610379757227830934950856640010843749662322330657855007091538005014772708124262816814774637194474051463518110090468034197622761236332800 (-488633572024103171967388107/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935136294591488327278469805215033624257371243040837848713257449280117814566718066012901027137037806371930002147428728841233233640192091636623291819453115072182648364331860853087318270415302374512591789068734935817226785213399184700556984243654785 (-387997845942608300152203771/103140100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3293648590958737472984917751056435822361679986352036242903135852087098667751612989711327934526794957360391873086572523116680382385302446442506861236990000718020933276962088804653375655557842064686010389213004448594067634312960149465453517539598465 (-195631829681493899946314961/51570050000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2388830080359144469649978621134588103849178524118122556266638295670784484955563276765834038598773779606592279454746214654835734930641688829360084564063041962677513834305886249546295152530705014598578065913309916485374733542006454999374444240142592 (-975020689579983658290064341/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2110118094916739624299331661985072268525001045632245374602212553444925315406176833322892689919029583948393172564065635719843844916728067082743545124702385132754611350318833032436088047984973085234516850645462726593669418494443295480026881207242881 (-1935013914205799627086239957/515700500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1846025913446942980810731016781090971039070875871000993447480055859792320158066361220964288739348843720695696001813760064722088894716099522813654179137635021858998451008243715001361099149792683649377574781388961452284159839726358939060809526194439 (-1951785779246751898110613437/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1497860905501985314652955886836554974126010294709025508202188387394205850916616522728991746070334472601126452828250940307303180201371392338541108073591151729916191451607755675854877291534190551853900503932321728350266330274480126551043419181519112 (-1951416859777422670741566489/515700500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269450496816473281564241533792222623486761432264874081953542297102074964933472377201187256226925307723970264518693622057035015805017444412266150023760948250265739838658831818670607731974128422525622682338440875250336196908057051823900561579598087 (-970972710248278005551250297/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1685046188069729884095218691867924738449355541455530488036927710072980410940471681948639090562064533950060885690147936466970489982386188525680281773200818100142750264020297855806223195827455572702087799313969771921394626316593015067533214131269895 (-1951441472862113234962288797/515700500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2857531326579113577645239646905686137198537611188993925944431978848945546584937079389500899619375697565061681737072841302158115023547702723030522967149513890348392381638585281827801392149963037695915146710608458475091709848661312230969209876857096 (-488153850828637534653180927/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1011631142388514664176109445192055916262356679831186767060640586000395148005242996158742869729500280680765883150901083655871196866347471579709587567129850592535709223364544640786384382931550761954799519912282340534758869072264905722674877838934280 (-60978267851229832015807869/16115640625000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2407382111421161230371781277179023228191032411501826129615894472869569541758116829710269470537256904947401045986059416153895244932139603512228352782844592918327402511495335931901813227148885904324079438688929450981449626823310495847453824873677056 (-69796578211594197098892861/18417875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1494093190831163584546760772014743365321114212886610267226022047845117925489842268552881894362294937376558543580142765309575175268556106061369429587927929896861265332320753815742122298882580345398517570785583159021275780318170974461895873973686528 (-97734391512930093221369037/25785025000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2778076282427240966453078204818300074518390486502879632870141819778108519178920000996255040740949536594360429345634404513555838698196149583379782612526935830156971599059660255476420103213044561929796876646458154807648254803454431524303381123993856 (-1946791831037533946509505409/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1537224591016962193254253608764883933624823823313634819582232923351381870172142141428313019483082879587843049286134536805856608163670548206902577284422741136479702370903999720542429714223069174912811889080473184361689380443342973980585232944705792 (-1951981062939776752237146003/515700500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1075162707605355955603369810128316693969053357797132427807992820966159681098332514037296395586122509852952363665383793439096365408056313621076137844885021713588929790840354504337687875322671156038963630045854844629703663365112273970532015587065986 (-24342825276160280808496161/6446256250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2171979270424281542809949170845632703324998612772269517141818047197408728170334103480838148597129396566470663174142951593708143643757209740787216630334177901172518709540565568058843269914063529609992482255545718087352600086631222723711160357859584 (-1958345127998800014416833521/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1451795657106513360465360128770684225640155045365001770491603455973674609777582612063947138811222897357529247390987411565453283738199454383280970671842279479954893455223756008981103387697842180998789944589160233522819107623823882899420543471952128 (-1957392034300092639814556619/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1000871545740052707953699908989238660556905650637170757980983144879260301369590845167377734666870585498520568379780228126133873306912064718442333143439045655260574290615765029039904270788911436051085546413128068018623665469987506353358245926768769 (-978286836775112580067639179/257850250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1785629539219329674648857634895316199660335394957485486010119381504969404256439092435009618337007101387061162916685814855833214710707718054886646140868127117542410857358104986231489733400145782940982339482232162061766599823923101895860359126364423 (-1951302190836715642029095589/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 968269409188535716034459357760829836571480484052924858158210184620478257479196067382559654664364958909042832900935889140672498508037860348120003191500769268290740487730894429127477104765946260794996892036132849580469543469310570279372049612202247 (-3976201442297128854583317/1052450000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1220446968884825205256436149344251582543190717260333169807712725943726322921219564279569617773620393944367308736632902282999435701112601874274942716236076204072451473633341502192663517445530729846024760600110606292391413907542399352435536821657863 (-975364520007719611666432233/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 812506154852345066934522744759078278639789966551004006612261893862024991798699035373638228737191549276977627646369836148712853308661514666441708157070546268395352537299647395885239347210477565420812982635948949064560166526893099777854710637539592 (-487864593475910923580320011/128925125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1533919157284244301762243131396316714628858038036434865864047202817867006110229974933966469755672800476367972186248577391590200943290138070018504214050114760739646361630853861736471220101216513448195498555001600237823404367933134805035064326426887 (-40023725439734962670804169/10524500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808891662929441029351724098067596377927302389815220925126406998698003332812338845814876678866654010424049763504254763718619088336356590643916394264536769024208134908568295761561256580062973350634483354661353796152579767488976023027375030611767559 (-195675011937794687415458769/51570050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1040579727969440523899298632881234619902823365065338308872057044926394541305596550517926697114912062603362584456951605496077154948039469083247364251719990814103840249536569394768636335307187082718259934191664134309804013167416917771639583162597639 (-1955226207526679101114198911/515700500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 836814167045026568257781348569110008906436630224139315946639086991025546520680072617221643536657788230609442440070580839791385754347149289000732352626126537031085064763242934927832842581034433771379943509695199349484451428114544491382200435245320 (-244887857947546189736415639/64462562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 615546058017695163021085755906506453422258183102205399395480352522976042092031288974345002614486095398667963625686602065514832980203108281589419509816651746640427003746326881021911981092066615989296365126582677576708154915151762341602122625372424 (-971067118607141016595191957/257850250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2857812919954246352276474571166424085087266714365153453986811997900367686427198993072094803130545036613604620384753931400119615951757804726821654450554753735471024668914195069567775744792162255237110109557156722623790899895270190067294937635754244 (-1956660855105597742589121867/515700500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3273903167641754416987820752637303296541752273828706546301866238151504005125215054823573638097453855598256630142740140349672002681726969818773512493158835435029902605613917691739857780952714151688726508856141603464022187620985984004081077701582977 (-1944590184858505577239898361/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2749934240076448076506509375008138016920824977693008048558446735491312169276303370108981666696222782877993203656148578325550023117222331299393959028467820931533810720538475319503418739032223459357707301627983636757127383418732159327096899822948612 (-490113588106080230813648313/128925125000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2547480663085566299487265547328011065886050316925247538872605869841625967107297870001616628719277892252195328601013770111826030935029624410893177785709661133200275482713545737907100452617525754531830247203449908718474933305636021591904474327359758 (-1938441166409519448102145233/515700500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2345488820047229096115014505150902106913753466461016363530981911837471031060506900329142614933613026777751440079242890178687159757578709158784826044130913548776028897998593389118180918879090600831535299974175898238735028722314290860399602416312583 (-974248436753756851580511003/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2339993230089555439932976237630559952543206151045562235628908658293155571092281745491320920910924148496713143494863446265703417838434991213503320649512217538076179510600218435072244694828764129544905353238139908551783111664331245093439396827279624 (-977612482721844888231987/257850250000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2091101985678352704928509383471981898131727385300431024989665165180937845822017006058020564352834039818259235649191928753346900472353605674778404530686794980728342504496863278836696713303096716804971425072384782259957094680612223828975295661814016 (-1958681488071436024035051327/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311659806236375340161015189790039106611717240642522661656263616507297242596438816205299844724125630118641027348788213256979721746274221863376707600655344067010683366682019948819746354162957596524587189123879208905263797054977300733824065861095554 (-192208664688419988769523217/51570050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1484672953441112430061610118001978646049816164324550643868892991903904402641906230672594832756873501536566968193696136934184792377714825631171479905509776874405528743459306267543719840620897439479233235778458294707983616627667288530306251637965070 (-487051955536115927369252103/128925125000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2320331339281503293838846328942056451849659549289986622279065171637581481790704865351191545155769052391186250014317101794884062681907372621330076133849059565992423227753590848587896404491784038629369455200062601883613396267410169677059347988050176 (-390195545524247808992988669/103140100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1911257483734061464703179690590152000133786990816934337939170379494061962930224774714615834574025190045231830601788397689690236951602950019702941656687786278505414448845047958761711684574192764632882970322397055747358126415429111042375219719741696 (-976775673978325025406198831/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1463704001569558412458245001604328587110118801323084493385956349706414595715146900028605329353920685419879945359673049396517597263376817248988160363666575747793557290370892483880179633354368089031256351591700753119673874421118309967049828595183745 (-97635015335783147473604133/25785025000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1383082680018285011573482300018753951776948690534708533116179265714081443798599128272853875266813098955320733371878728818207378067842252703757201190714813387939112956183486772572296118007025868276987642697044462048016183598983250122461593740030215 (-1962360568186582160867645091/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1078983636156984271178073105982238767918748391588045253635437600213033657401321498804953048898164688350280774165641123559862304929122953333587180747526942945160905184302098205062671830052575162276954349840754587274315871077871125845459734998814984 (-1961031282336941315217484923/515700500000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (99813/32000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤212) (j : Fin n) :
    Fin 212 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough212 : ∀ j : Fin 20,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
  have packed : ∀ j : Fin 20,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP25003D8000N128 (25003/17003:ℚ) := by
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
  by_cases h212 : j.val<212
  · let offset : Fin 20 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough212 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3219046480826638346178743591769656315901108797421360404527845003899941816621103595454837703191949759657173350781610379757227830934950856640010843749662322330657855007091538005014772708124262816814774637194474051463518110090468034197622761236332800 (-488633572024103171967388107/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1935136294591488327278469805215033624257371243040837848713257449280117814566718066012901027137037806371930002147428728841233233640192091636623291819453115072182648364331860853087318270415302374512591789068734935817226785213399184700556984243654785 (-387997845942608300152203771/103140100000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 212 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3293648590958737472984917751056435822361679986352036242903135852087098667751612989711327934526794957360391873086572523116680382385302446442506861236990000718020933276962088804653375655557842064686010389213004448594067634312960149465453517539598465 (-195631829681493899946314961/51570050000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2388830080359144469649978621134588103849178524118122556266638295670784484955563276765834038598773779606592279454746214654835734930641688829360084564063041962677513834305886249546295152530705014598578065913309916485374733542006454999374444240142592 (-975020689579983658290064341/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2110118094916739624299331661985072268525001045632245374602212553444925315406176833322892689919029583948393172564065635719843844916728067082743545124702385132754611350318833032436088047984973085234516850645462726593669418494443295480026881207242881 (-1935013914205799627086239957/515700500000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 212 16 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1846025913446942980810731016781090971039070875871000993447480055859792320158066361220964288739348843720695696001813760064722088894716099522813654179137635021858998451008243715001361099149792683649377574781388961452284159839726358939060809526194439 (-1951785779246751898110613437/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1497860905501985314652955886836554974126010294709025508202188387394205850916616522728991746070334472601126452828250940307303180201371392338541108073591151729916191451607755675854877291534190551853900503932321728350266330274480126551043419181519112 (-1951416859777422670741566489/515700500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269450496816473281564241533792222623486761432264874081953542297102074964933472377201187256226925307723970264518693622057035015805017444412266150023760948250265739838658831818670607731974128422525622682338440875250336196908057051823900561579598087 (-970972710248278005551250297/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1685046188069729884095218691867924738449355541455530488036927710072980410940471681948639090562064533950060885690147936466970489982386188525680281773200818100142750264020297855806223195827455572702087799313969771921394626316593015067533214131269895 (-1951441472862113234962288797/515700500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2857531326579113577645239646905686137198537611188993925944431978848945546584937079389500899619375697565061681737072841302158115023547702723030522967149513890348392381638585281827801392149963037695915146710608458475091709848661312230969209876857096 (-488153850828637534653180927/128925125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1011631142388514664176109445192055916262356679831186767060640586000395148005242996158742869729500280680765883150901083655871196866347471579709587567129850592535709223364544640786384382931550761954799519912282340534758869072264905722674877838934280 (-60978267851229832015807869/16115640625000000000000000:ℚ) true)))

private theorem packedTree4OK : packedTree4.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 212 16 4 :=
  .split 2 true packedTree3 packedTree4

private theorem packedTree5OK : packedTree5.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 212 16 4 :=
  .split 0 false packedTree2 packedTree5

private theorem packedTree6OK : packedTree6.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 212 16 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2407382111421161230371781277179023228191032411501826129615894472869569541758116829710269470537256904947401045986059416153895244932139603512228352782844592918327402511495335931901813227148885904324079438688929450981449626823310495847453824873677056 (-69796578211594197098892861/18417875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1494093190831163584546760772014743365321114212886610267226022047845117925489842268552881894362294937376558543580142765309575175268556106061369429587927929896861265332320753815742122298882580345398517570785583159021275780318170974461895873973686528 (-97734391512930093221369037/25785025000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2778076282427240966453078204818300074518390486502879632870141819778108519178920000996255040740949536594360429345634404513555838698196149583379782612526935830156971599059660255476420103213044561929796876646458154807648254803454431524303381123993856 (-1946791831037533946509505409/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1537224591016962193254253608764883933624823823313634819582232923351381870172142141428313019483082879587843049286134536805856608163670548206902577284422741136479702370903999720542429714223069174912811889080473184361689380443342973980585232944705792 (-1951981062939776752237146003/515700500000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 212 16 4 :=
  .leaf (decodeClippedLeaf 16 1075162707605355955603369810128316693969053357797132427807992820966159681098332514037296395586122509852952363665383793439096365408056313621076137844885021713588929790840354504337687875322671156038963630045854844629703663365112273970532015587065986 (-24342825276160280808496161/6446256250000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 212 16 4 :=
  .split 0 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2171979270424281542809949170845632703324998612772269517141818047197408728170334103480838148597129396566470663174142951593708143643757209740787216630334177901172518709540565568058843269914063529609992482255545718087352600086631222723711160357859584 (-1958345127998800014416833521/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1451795657106513360465360128770684225640155045365001770491603455973674609777582612063947138811222897357529247390987411565453283738199454383280970671842279479954893455223756008981103387697842180998789944589160233522819107623823882899420543471952128 (-1957392034300092639814556619/515700500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1000871545740052707953699908989238660556905650637170757980983144879260301369590845167377734666870585498520568379780228126133873306912064718442333143439045655260574290615765029039904270788911436051085546413128068018623665469987506353358245926768769 (-978286836775112580067639179/257850250000000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 212 16 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1785629539219329674648857634895316199660335394957485486010119381504969404256439092435009618337007101387061162916685814855833214710707718054886646140868127117542410857358104986231489733400145782940982339482232162061766599823923101895860359126364423 (-1951302190836715642029095589/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 968269409188535716034459357760829836571480484052924858158210184620478257479196067382559654664364958909042832900935889140672498508037860348120003191500769268290740487730894429127477104765946260794996892036132849580469543469310570279372049612202247 (-3976201442297128854583317/1052450000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1220446968884825205256436149344251582543190717260333169807712725943726322921219564279569617773620393944367308736632902282999435701112601874274942716236076204072451473633341502192663517445530729846024760600110606292391413907542399352435536821657863 (-975364520007719611666432233/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 812506154852345066934522744759078278639789966551004006612261893862024991798699035373638228737191549276977627646369836148712853308661514666441708157070546268395352537299647395885239347210477565420812982635948949064560166526893099777854710637539592 (-487864593475910923580320011/128925125000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 212 16 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1533919157284244301762243131396316714628858038036434865864047202817867006110229974933966469755672800476367972186248577391590200943290138070018504214050114760739646361630853861736471220101216513448195498555001600237823404367933134805035064326426887 (-40023725439734962670804169/10524500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1808891662929441029351724098067596377927302389815220925126406998698003332812338845814876678866654010424049763504254763718619088336356590643916394264536769024208134908568295761561256580062973350634483354661353796152579767488976023027375030611767559 (-195675011937794687415458769/51570050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1040579727969440523899298632881234619902823365065338308872057044926394541305596550517926697114912062603362584456951605496077154948039469083247364251719990814103840249536569394768636335307187082718259934191664134309804013167416917771639583162597639 (-1955226207526679101114198911/515700500000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 212 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 836814167045026568257781348569110008906436630224139315946639086991025546520680072617221643536657788230609442440070580839791385754347149289000732352626126537031085064763242934927832842581034433771379943509695199349484451428114544491382200435245320 (-244887857947546189736415639/64462562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 615546058017695163021085755906506453422258183102205399395480352522976042092031288974345002614486095398667963625686602065514832980203108281589419509816651746640427003746326881021911981092066615989296365126582677576708154915151762341602122625372424 (-971067118607141016595191957/257850250000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 212 16 4 :=
  .split 0 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 212 16 4 :=
  .split 2 true packedTree12 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 212 16 4 :=
  .split 0 false packedTree11 packedTree16

private theorem packedTree17OK : packedTree17.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 212 16 4 :=
  .split 1 false packedTree6 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 212 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2857812919954246352276474571166424085087266714365153453986811997900367686427198993072094803130545036613604620384753931400119615951757804726821654450554753735471024668914195069567775744792162255237110109557156722623790899895270190067294937635754244 (-1956660855105597742589121867/515700500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3273903167641754416987820752637303296541752273828706546301866238151504005125215054823573638097453855598256630142740140349672002681726969818773512493158835435029902605613917691739857780952714151688726508856141603464022187620985984004081077701582977 (-1944590184858505577239898361/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2749934240076448076506509375008138016920824977693008048558446735491312169276303370108981666696222782877993203656148578325550023117222331299393959028467820931533810720538475319503418739032223459357707301627983636757127383418732159327096899822948612 (-490113588106080230813648313/128925125000000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 212 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2547480663085566299487265547328011065886050316925247538872605869841625967107297870001616628719277892252195328601013770111826030935029624410893177785709661133200275482713545737907100452617525754531830247203449908718474933305636021591904474327359758 (-1938441166409519448102145233/515700500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2345488820047229096115014505150902106913753466461016363530981911837471031060506900329142614933613026777751440079242890178687159757578709158784826044130913548776028897998593389118180918879090600831535299974175898238735028722314290860399602416312583 (-974248436753756851580511003/257850250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2339993230089555439932976237630559952543206151045562235628908658293155571092281745491320920910924148496713143494863446265703417838434991213503320649512217538076179510600218435072244694828764129544905353238139908551783111664331245093439396827279624 (-977612482721844888231987/257850250000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 212 16 4 :=
  .split 0 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 212 16 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2091101985678352704928509383471981898131727385300431024989665165180937845822017006058020564352834039818259235649191928753346900472353605674778404530686794980728342504496863278836696713303096716804971425072384782259957094680612223828975295661814016 (-1958681488071436024035051327/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1311659806236375340161015189790039106611717240642522661656263616507297242596438816205299844724125630118641027348788213256979721746274221863376707600655344067010683366682019948819746354162957596524587189123879208905263797054977300733824065861095554 (-192208664688419988769523217/51570050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1484672953441112430061610118001978646049816164324550643868892991903904402641906230672594832756873501536566968193696136934184792377714825631171479905509776874405528743459306267543719840620897439479233235778458294707983616627667288530306251637965070 (-487051955536115927369252103/128925125000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2320331339281503293838846328942056451849659549289986622279065171637581481790704865351191545155769052391186250014317101794884062681907372621330076133849059565992423227753590848587896404491784038629369455200062601883613396267410169677059347988050176 (-390195545524247808992988669/103140100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1911257483734061464703179690590152000133786990816934337939170379494061962930224774714615834574025190045231830601788397689690236951602950019702941656687786278505414448845047958761711684574192764632882970322397055747358126415429111042375219719741696 (-976775673978325025406198831/257850250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1463704001569558412458245001604328587110118801323084493385956349706414595715146900028605329353920685419879945359673049396517597263376817248988160363666575747793557290370892483880179633354368089031256351591700753119673874421118309967049828595183745 (-97635015335783147473604133/25785025000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 212 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1383082680018285011573482300018753951776948690534708533116179265714081443798599128272853875266813098955320733371878728818207378067842252703757201190714813387939112956183486772572296118007025868276987642697044462048016183598983250122461593740030215 (-1962360568186582160867645091/515700500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1078983636156984271178073105982238767918748391588045253635437600213033657401321498804953048898164688350280774165641123559862304929122953333587180747526942945160905184302098205062671830052575162276954349840754587274315871077871125845459734998814984 (-1961031282336941315217484923/515700500000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 212 16 4 :=
  .split 0 false packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 212 16 4 :=
  .split 2 true packedTree22 packedTree25

private theorem packedTree26OK : packedTree26.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 212 16 4 :=
  .split 1 false packedTree21 packedTree26

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 212 16 4 :=
  .split 1 true packedTree18 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree27OK⟩

private theorem tree_checked : tree.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  rw [show tree=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S4CompactSplitPartTbjdkGrouped4Support16 (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(99813/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (99813/32000:ℚ) (25003/8000:ℚ) (25003/17003:ℚ) supportGrid310SharedP25003D8000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25003D8000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (99813/32000 : ℝ)≤p) (hU : p≤(25003/8000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(116984359369/103140100000:ℚ),(1233198671169/515700500000:ℚ),(877/1250:ℚ),(49769881681/200000000000:ℚ),(1733642521181/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S4CompactSplitPartTbjdkGrouped4Support16

#print axioms solution
