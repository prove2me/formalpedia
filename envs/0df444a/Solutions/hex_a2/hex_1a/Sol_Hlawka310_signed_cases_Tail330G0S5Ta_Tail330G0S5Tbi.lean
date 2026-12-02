-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S5Ta_Tail330G0S5Tbi
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T17:33:07.312123+00:00
-- url     : https://prove2.me/submissions/e849f557-ea70-4de0-bfa9-88c1364bef67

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

private def supportWords_packet0 : Array ℕ := #[971322637141335113608502890984811834065737853779514404648385903243914577743066115610203373154028040956916450409408178429294505623702922533812012214597567684177022780902492316525295484907248506929232385421022384071295883733455134487306501060268849030006586496030598436471513484176481339601864215457883995487833103551502997056246419040762960879567209690487453821384019857825153258554390791521483151335169809030651607,
  1024193170842853762577223570692752181609395583813659820506980715255876777652752357611257858230185309205074284249882657163207535869941568171163772402580496846666543499138016695814246247778289259495085029469004828613355720073319154575587351504875565267422432972263832822721518137942228391693510611822345055573651512830309937662157463798962118666196080421994201757541055336191676796613745130887183715758176876184723847,
  406295642526027386960886798443410966637367577743428445933243499672631514477679538030991506265019638926044128283591770782060031400140736320199252784591663799239249213937855740606309102508395186366449212529377447179600357314197191831428894428604804928821330695155624778463488147732473622901191465485167102927554114833140686560629532997211162113017151161816527584533957886299726666626638775671028656022159084927293909,
  949504951757094717591210717720048891033561521565639955826589769072980599551728787742645964500146630104638102451475639014411546109771244301075633326194096995855517615849361135479258482859410732522336520942738140573442482266398852099525973999245970565313501217703726510515285552938682147713330321674036797943032547847161257725864268734789636726746341182921553625296395133769561486113168068029342558319336401641633888,
  845527953481840095135774450178486932696495748832093857743746622241079243357596360908003736450891563964751267408951022512344505472119232127132068181627646064098222364361202965322431229885794830777230162618822858305919621671262795093321973249349691837983904372309723361500747596478906640659520826760324545019009412551177984325012662246966617070448366769080002906630018820311604657093818115277668678212712667254196750,
  1019382403781916614905365541060817705678091922403634991601347271856783337898301739461870968432123278115136385551295220884230220712422045418250629265251533363751902516476408591051074427192877109156207228579245321697961268865145850289141111837180343709446175321466787017015192731956714283353525884817410042444962368583836889412108930990564328398489373955193307311761632042327909657286229131345479781553367606087430452,
  888953190111368643733796553063731011998788992981217459129858009035202260532645886280468074995878988366496743810448318642128100351883451447664680439724803653386224693857809922011919124853237144075963194573824440260339807068367713116744127660636653923688815652847456287542850498724725027155163642176002197881024840634840720205221437568336055082131551712756595285320892122254564896848911438877320278149105501323993625,
  981493488789109727415000730271593717110301963282593467431105952825188159474977809715912462551474631774666557772973360650988861303838747594461291949113250039725134882890646070849760656502816965302612128939345333667079652400170814035721169852990476629485903804549009230907812028057943359210526059754197544590571298002948324053887668564701181570939368253583758799780212486352226609155894197332152491545767670527219668,
  878657300371572965250664571873924946550919355134789885355378867655890975433355909230176876097430320065731102466234806166963203615482238508022664694176726508871502635437347956273782865178455164970062513945244891819714574170946610784980950025659680260756315307861799024404895058479297984146087259865062675021278147012973411235457876497760271501970289476825077512915452410312826674101466630764685763118480989600591404,
  792251974336595738842951368286073014202344516014790965344027984196146920268838071696939954212070382085746201974946507649280494836414171552599121408711380517190008129874526139054261009566585537070822617437534211084508405817436419629175898400467359563595558957387534701978871133013487048750341598167141250621413496726170332764891573286876603299026299141710357063257460513337475897742085040693027264295083945159233680,
  670568633012180169461873406695669900655900994286867845896913368970386595177604027913539970683516425754604262431714800006912884768584466491501403271779127673704258025128795450297727202862507129421562202640010763377198562782329545883516917806944860592586069585701084290813920689231190196312446021369702214265007662279881295438346273289135413208100148290021748570149323237964917222832807017811651828385770923365901838,
  1041704129522752060210536491589834963103113264608875548639374322596886091897412738287128259633935015340899631618810468031577777654128572673140955049114844113567766886631465881676444878990928561252965403760579928528882905488036699939387809128326304502085608372105844432808456233680810155324548256024001224241549594042456272810536206207443479061623242522291778682319889207796315231390476052792494485668606961618132119,
  817388814022809965162333745618636839353257990574959407720809742432422822037259569183548031429086587962183194327145876790073938710677917262205402602059199896765723100798409904965320963545639988614938239862257838486590424051749172827376928103772627592168411301496407721345713007265706275728129154287319963874457748677023194404089648453072205685763077938949119698905336228028494138146763162053405831229050038666588526,
  699300044225675937799979880025013391201748509584496151269645480903393530593112832191838433436146894809227513173920120185610527290419328094971949102294391001452435049350253964740418439802535829393425899244080779337011808660038821495371169388692924066209508424578592387584097893668727203791930555738110694468523278921666875058573837407631120390495520237809186342935604499847855653983389553372027921703223078501422772,
  782737718986349834879114648734995149405166803590806114243462156685178957553278184305346620312813870702434165363602998193233917609753104558811872364511269712765818370524428594194689284375522199820651130109102268856220479648316904113880069954761264413788815224436195108431054106431608270705075060724667337197975007381714144764325555819595097457824862577420775855348834085876994244525345555332663187142932864325191839,
  937256980553779907416230017443473630206336625419935020823456449767365290230993904721909347074980947831902025550771213180589887635324990354270689839545568381177447832404428069671311386610185893850509854309730165608389299415716603338390687363662431806374854289730302030916684246993398878945106878995852389258051255876692058058417711278314662613353676366538732597969469414607725013227977865366247918540974448127231540,
  21788821572634014150388018]

private def model_packet0 : ClippedChartReplay 64 257 17 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100211D32000N64 (by decide) (100211/68211:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001477/10000000000000:ℚ),(1673267/100000000:ℚ),(1673267/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(121630450673/125000000000:ℚ),(498233/4000000:ℚ),(829291/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(1673267/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(77843488427/80000000000:ℚ),(1751349/25000000:ℚ),(498233/4000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(1673267/100000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(77843488427/80000000000:ℚ),(498233/4000000:ℚ),(1751349/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273472637773/312500000000:ℚ),(16021029/50000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584097594969/5000000000000:ℚ),(53147781/100000000:ℚ),(5659821/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(6586391/100000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(2354277/10000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(15094459/50000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(25404689/50000000:ℚ),(9038909/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3316316031201/5000000000000:ℚ),(10124787/25000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(24829733/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24829733/100000000:ℚ),(24829733/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(26264355629/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(26264355629/2000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3307051586485070738262324910123668525081893753353973968251962752407775546741923044538458405813684950235584884790772504473784741838091687299622469805967400540786331021871666668055764653960327161620154907939443579986840149584531453315876187629695232 (-134195147039534525402104503/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301492650390285196980074858518348401704906678293519697898409313733459241607760786736456887293037215312088400923815377674948278940903120135639344959771108898237304687017723544144461758405027955344167555122510422114562371801050626945292589663793408 (-66984787491591686602234461/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307286243289859579230633880932133503381240225913662395329347451966872890963217194203322962437707651959378960233484359489358746744130167705982915308622377873215926302239318032634195506633584353753818596148926414707152782405917107919333551639638272 (-2684093376296376014349/704630000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3307034421557292346884178628091463683593039241276729914172163991581397544252170907792147588407637018934092943202081322086209750764221368507645930550724314282843299499737430768929565023908315689031065372924310511614746057099300043851329829183393920 (-67097225092510620371734461/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301901430931337801301675945486931817303039222172556129305206441305307762606655980601771291192718678750377846491027199505706344956098544605114117347931622078576468525916913652288444506035427081846535823376420182734184662251699250990871964349903105 (-133986161000170440895183341/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307260508921657682934785683623650101926221471600837327626205797394560237874647346388006927875076912222544158748634516975069518628577507810806419734642923750051784025196038829972976265108281952569453103193872107543418198639535057315672931465277568 (-26840724783786408481487643/7046300000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3294324039983242632380154860643861564061709719659022459539299575092432362322041046346022656236682758493522759796326676311242834686630848768494261181781603596356149306860949379483135299088921238590831748949531541636812810882861750950378287780606210 (-534714722318320630901451/140926000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3311891236569841769338684430312337345678498650648948181468799227177784537321637807678798693519167420593882971867864248802061612256324694266981740958122104263503136968334166956773631788632907586801252397810821158161778852180490927229549214171148546 (-537566126054974714036251/140926000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3307655614823736993839251777780635703521117253022619136763083062174516586446865147507738160388198396389971213643779034651303154333329876148837958814216007073759917099447216089674350614552967684479377363843630753251719352724179089812395757756977282 (-33554913939287163449451969/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301234551347255726072637978594081739502688925811156753155601482211117415556863087336637553646583795015727486369815688998957086870337998821838313545780286268424341646326006714771139561719944857431739878093700377495345616473228623403746592439447682 (-33489776018514441637730949/8807875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302674634089306751817967322174359402834110511786954011465424735388152666267125060386819836590336783168133167692479643934943337421132771031913802935188284547357496245368434023731375539692808642707002987949289008620326958973194131821313111495815427 (-33504383999126620474710489/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3297674300484863059105892369446352244780423344641461788177507341411965445718373509044051059244095944189985070946085749045628570782683489531677954363170666592491092813130757688026896649366825219354020094418764086020017617024288366538599275987742979 (-1070517039025619346411651/281852000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3282681582595709161891523812154175047392717378287329593216081245047701565086731677115094831842040718234683570193992073434194481957892431033280313335762616209956520401664347357932052809971417285296589823113753173997990522359447262501918333334716546 (-1065650012335919942088153/281852000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298184429635909911828306241828880307605771351059664357326245641991296937170128599532961919274246122303044628422933136590659532157609281104735787284484128364359427074141235606410104970274776153842634562968256484251506945238425030137383596188725378 (-535341317066231111596851/140926000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3312746982453348312077257435700641846610749890182143046502450815826169229419836611623486791685465398454011706703550246254073353203640482190486988611268024168597799425618721740487714527077381043491742306691708829752671448466483110341478163461189892 (-1344262580395719887829/352315000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3311007698610553264960665710737325324307118261906498657674804297053118373394492481056810607129433977110434232687375847905120151567628839912455651102292635573980470599419582188794588411053681166752869094840145929317388195802620234716085724265853188 (-33588919815389891238210633/8807875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3272506973979075485193101955271658441281570053419244628317842287215990209769132335769952815360498104818866650004973756592077165599529963099335532710056526374954346596443002603657487541180819999467541067073294489222552394811469932547723502318813313 (-132793380108247546674836157/35231500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3281752332271852396000503190354218139972273285081996184908252603168911601201665184565349317637948843593013534697287645212528798886570026764763519316691455586829955550347890485999074801954628341791217672060375566836169631135077048225782088649945351 (-1065348355599266251980129/281852000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577500585001018355407992001044206767784948391539820403729893025177238451302839810202533677193523842752895583770870887234102826499650186718089554141067068783274560605407072960490483706285626201001809094986598870019680029182760351427038763613929735 (-738483601285357938277979823/193773250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3240308747192444596229538909008460047022448424654370277134233314129922683049154401694589709290432987565097373020046922980836198971468941605542709640838393976516647821941613316012966865263280461513673610763741309337870056885433474752030608828559490 (-131486823963222857355986157/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3234422401170231281378783561100169646145259175721383240507960793144535687208244202105598368733288182506142007120454263733196927570683455243818629470600323142100670271879471086217320811127498834316149024029146161680278008181442102402199037193732225 (-131247964362898778539815939/35231500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254982911110839932465050319353451501008860393021742355473793285979715815993433955200486460414668751097534896812440408003071349681121692557082758225719414809395800824409829350268599003298297150179143752906404629149349088656995110436655053652840577 (-132082278245785768404615939/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362441569522610600596806538396662510588557547465372025891175900494978323810337491737662576450679950092629243810780865891002045082981785412530896875049524746215216845908382327204726233193876972095690537517252334168291710252456849081410324107735169 (-73718752364723587908208551/19377325000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3299075104454395670114756810429133265150506542465223609832722987545273614411702319779194036743523651100277461394420688178874104295180104509399195379687899579298969574363005187495408370006748505792859686609677093113910375438898263225657795062804740 (-33467868616540669830060633/8807875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3246023730453118775211095709178877215397232250502853594666977830029394433692590048435974860793691346463426792083217597837046103015260423417560087648115743719234493639124270720392547207406420753324338723110262577437651602738446230426007101654446340 (-131718728212073717821886157/35231500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303458360207553173106804571317353890792680826757259884909340750633845015384817185638903262852951244997936936514685701221813595001456568576945305376473197328787834557080997882516126086261338430071892174604543416179478623833221718528368559581544708 (-268098675350529430056519/70463000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3234897393010848922875845079983917664263573150196923183623838283634175371521551411558997022794581029883623188227418522928056357091082324621246423548870913012766703112854634475923310261219920207105720026528357585128807133668999405855222726095437953 (-131267238428652384911484957/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2596148911568341993704274918701065549779368699254413565115421774560340201839318486580780504724917390545203461170209425371597500126227996715363599434518276574707101683366665051348905750593376833681979398180520893300180651746307161636932306821202183 (-67249991531660889123675291/17615750000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3158017244307323099613234299022410603957282891082351287196909656554302321931267864813592232151853725872970168506901550282340772437874293782566044128643204723227650289068795159276733820808880217272360402399473986850063869370287489448616035677749377 (-132066356346658355703630231/35231500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231577581372010243866068354490204952739572308194397525925204375338474199392127330058244662025029558593673022263309554499052026494719318387468666731152611733566423735156752940862196207789268421290149440021485459294459776318958236812927820806688897 (-65566262537716659989294673/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2346611963728267609007946320039993213652813449652466143999679839934783912227515039429666045531680636671558446389174761453025595649900508152512840180803059820263347728584729545396043785364799532122952443708785525065450992583808239585506450900881537 (-13396672094571996988079193/3523150000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3275303919517423677524075711933308335568998398481076856858406047347884429104072530785852564953828361788072602084370553679712776469803407636274092223531275409758738113109713636765333535292658703672844711988570373883747175384679894857964099368661252 (-132906875750965012553053563/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197168907800878726197051046848596874537936346099492939045234988659826242621492438716981513809931714267679351075989038805518817045788929260558400033384463004233167658445491547123423739476860656259221900115064409627454503553352615904640693228986497 (-129736272142844263750856001/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231311381733322182200087016899587514558142126967766642762911709041416877593308887333510133257042790344344283524971896662396288467059411556946949700005358343149819624331148177952313884595406863028940673543653054336223746905477143281431416368795777 (-131121726002999605589715939/35231500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314564771747318250313726686257408767682899787695790809280721532095216001331261538442233017806895077115740565482647596358362760495206875483888319889605085138663920216093166092166555731200457943274240671643054159075905990512699904918664570682957953 (-16812502526530378168268421/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081452055098025042366468599042509784795741544842634114341592801023954585718286896049118696078731621473943851596003415350462719145208052972808195680209066142499265717419122144953827732707142895898805184164578284596373114277640419675334120988307585 (-735966589702494148623577077/193773250000000000000000000:ℚ) true))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (25003/8000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤257) (j : Fin n) :
    Fin 257 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough257 : ∀ j : Fin 1,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 1,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet0 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet0 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet0 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h224 : j.val<224
  · let offset : Fin 32 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough224 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 32 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex_packet0 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough256 offset
    rwa [atIndex] at valid
  by_cases h257 : j.val<257
  · let offset : Fin 1 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough257 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3307051586485070738262324910123668525081893753353973968251962752407775546741923044538458405813684950235584884790772504473784741838091687299622469805967400540786331021871666668055764653960327161620154907939443579986840149584531453315876187629695232 (-134195147039534525402104503/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301492650390285196980074858518348401704906678293519697898409313733459241607760786736456887293037215312088400923815377674948278940903120135639344959771108898237304687017723544144461758405027955344167555122510422114562371801050626945292589663793408 (-66984787491591686602234461/17615750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307286243289859579230633880932133503381240225913662395329347451966872890963217194203322962437707651959378960233484359489358746744130167705982915308622377873215926302239318032634195506633584353753818596148926414707152782405917107919333551639638272 (-2684093376296376014349/704630000000000000000:ℚ) true))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3307034421557292346884178628091463683593039241276729914172163991581397544252170907792147588407637018934092943202081322086209750764221368507645930550724314282843299499737430768929565023908315689031065372924310511614746057099300043851329829183393920 (-67097225092510620371734461/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301901430931337801301675945486931817303039222172556129305206441305307762606655980601771291192718678750377846491027199505706344956098544605114117347931622078576468525916913652288444506035427081846535823376420182734184662251699250990871964349903105 (-133986161000170440895183341/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3307260508921657682934785683623650101926221471600837327626205797394560237874647346388006927875076912222544158748634516975069518628577507810806419734642923750051784025196038829972976265108281952569453103193872107543418198639535057315672931465277568 (-26840724783786408481487643/7046300000000000000000000:ℚ) true))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 257 17 4 :=
  .split 0 false packedTree0_packet0 packedTree1_packet0

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree1OK_packet0⟩

private def packedTree3_packet0 : ClippedChartTree 257 17 4 :=
  .leaf (decodeClippedLeaf 16 3294324039983242632380154860643861564061709719659022459539299575092432362322041046346022656236682758493522759796326676311242834686630848768494261181781603596356149306860949379483135299088921238590831748949531541636812810882861750950378287780606210 (-534714722318320630901451/140926000000000000000000:ℚ) true)

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4_packet0 : ClippedChartTree 257 17 4 :=
  .split 1 true packedTree2_packet0 packedTree3_packet0

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet0,packedTree3OK_packet0⟩

private def packedTree5_packet0 : ClippedChartTree 257 17 4 :=
  .leaf (decodeClippedLeaf 16 3311891236569841769338684430312337345678498650648948181468799227177784537321637807678798693519167420593882971867864248802061612256324694266981740958122104263503136968334166956773631788632907586801252397810821158161778852180490927229549214171148546 (-537566126054974714036251/140926000000000000000000:ℚ) true)

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 true packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3307655614823736993839251777780635703521117253022619136763083062174516586446865147507738160388198396389971213643779034651303154333329876148837958814216007073759917099447216089674350614552967684479377363843630753251719352724179089812395757756977282 (-33554913939287163449451969/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3301234551347255726072637978594081739502688925811156753155601482211117415556863087336637553646583795015727486369815688998957086870337998821838313545780286268424341646326006714771139561719944857431739878093700377495345616473228623403746592439447682 (-33489776018514441637730949/8807875000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3302674634089306751817967322174359402834110511786954011465424735388152666267125060386819836590336783168133167692479643934943337421132771031913802935188284547357496245368434023731375539692808642707002987949289008620326958973194131821313111495815427 (-33504383999126620474710489/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3297674300484863059105892369446352244780423344641461788177507341411965445718373509044051059244095944189985070946085749045628570782683489531677954363170666592491092813130757688026896649366825219354020094418764086020017617024288366538599275987742979 (-1070517039025619346411651/281852000000000000000000:ℚ) true)))

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8_packet0 : ClippedChartTree 257 17 4 :=
  .leaf (decodeClippedLeaf 16 3282681582595709161891523812154175047392717378287329593216081245047701565086731677115094831842040718234683570193992073434194481957892431033280313335762616209956520401664347357932052809971417285296589823113753173997990522359447262501918333334716546 (-1065650012335919942088153/281852000000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 257 17 4 :=
  .split 1 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 257 17 4 :=
  .leaf (decodeClippedLeaf 16 3298184429635909911828306241828880307605771351059664357326245641991296937170128599532961919274246122303044628422933136590659532157609281104735787284484128364359427074141235606410104970274776153842634562968256484251506945238425030137383596188725378 (-535341317066231111596851/140926000000000000000000:ℚ) true)

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 true packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 257 17 4 :=
  .split 0 true packedTree6_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 257 17 4 :=
  .leaf (decodeClippedLeaf 16 3312746982453348312077257435700641846610749890182143046502450815826169229419836611623486791685465398454011706703550246254073353203640482190486988611268024168597799425618721740487714527077381043491742306691708829752671448466483110341478163461189892 (-1344262580395719887829/352315000000000000000:ℚ) true)

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 257 17 4 :=
  .split 1 false packedTree12_packet0 packedTree13_packet0

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree13OK_packet0⟩

private def packedTree15_packet0 : ClippedChartTree 257 17 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3311007698610553264960665710737325324307118261906498657674804297053118373394492481056810607129433977110434232687375847905120151567628839912455651102292635573980470599419582188794588411053681166752869094840145929317388195802620234716085724265853188 (-33588919815389891238210633/8807875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3272506973979075485193101955271658441281570053419244628317842287215990209769132335769952815360498104818866650004973756592077165599529963099335532710056526374954346596443002603657487541180819999467541067073294489222552394811469932547723502318813313 (-132793380108247546674836157/35231500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3281752332271852396000503190354218139972273285081996184908252603168911601201665184565349317637948843593013534697287645212528798886570026764763519316691455586829955550347890485999074801954628341791217672060375566836169631135077048225782088649945351 (-1065348355599266251980129/281852000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577500585001018355407992001044206767784948391539820403729893025177238451302839810202533677193523842752895583770870887234102826499650186718089554141067068783274560605407072960490483706285626201001809094986598870019680029182760351427038763613929735 (-738483601285357938277979823/193773250000000000000000000:ℚ) true))))

private theorem packedTree15OK_packet0 : packedTree15_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 false packedTree14_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 257 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3240308747192444596229538909008460047022448424654370277134233314129922683049154401694589709290432987565097373020046922980836198971468941605542709640838393976516647821941613316012966865263280461513673610763741309337870056885433474752030608828559490 (-131486823963222857355986157/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3234422401170231281378783561100169646145259175721383240507960793144535687208244202105598368733288182506142007120454263733196927570683455243818629470600323142100670271879471086217320811127498834316149024029146161680278008181442102402199037193732225 (-131247964362898778539815939/35231500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254982911110839932465050319353451501008860393021742355473793285979715815993433955200486460414668751097534896812440408003071349681121692557082758225719414809395800824409829350268599003298297150179143752906404629149349088656995110436655053652840577 (-132082278245785768404615939/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2362441569522610600596806538396662510588557547465372025891175900494978323810337491737662576450679950092629243810780865891002045082981785412530896875049524746215216845908382327204726233193876972095690537517252334168291710252456849081410324107735169 (-73718752364723587908208551/19377325000000000000000000:ℚ) true)))

private theorem packedTree17OK_packet0 : packedTree17_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 257 17 4 :=
  .split 0 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19 : ClippedChartTree 257 17 4 :=
  .leaf (decodeClippedLeaf 16 3299075104454395670114756810429133265150506542465223609832722987545273614411702319779194036743523651100277461394420688178874104295180104509399195379687899579298969574363005187495408370006748505792859686609677093113910375438898263225657795062804740 (-33467868616540669830060633/8807875000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 257 17 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3246023730453118775211095709178877215397232250502853594666977830029394433692590048435974860793691346463426792083217597837046103015260423417560087648115743719234493639124270720392547207406420753324338723110262577437651602738446230426007101654446340 (-131718728212073717821886157/35231500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3303458360207553173106804571317353890792680826757259884909340750633845015384817185638903262852951244997936936514685701221813595001456568576945305376473197328787834557080997882516126086261338430071892174604543416179478623833221718528368559581544708 (-268098675350529430056519/70463000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3234897393010848922875845079983917664263573150196923183623838283634175371521551411558997022794581029883623188227418522928056357091082324621246423548870913012766703112854634475923310261219920207105720026528357585128807133668999405855222726095437953 (-131267238428652384911484957/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2596148911568341993704274918701065549779368699254413565115421774560340201839318486580780504724917390545203461170209425371597500126227996715363599434518276574707101683366665051348905750593376833681979398180520893300180651746307161636932306821202183 (-67249991531660889123675291/17615750000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 257 17 4 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 257 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3158017244307323099613234299022410603957282891082351287196909656554302321931267864813592232151853725872970168506901550282340772437874293782566044128643204723227650289068795159276733820808880217272360402399473986850063869370287489448616035677749377 (-132066356346658355703630231/35231500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3231577581372010243866068354490204952739572308194397525925204375338474199392127330058244662025029558593673022263309554499052026494719318387468666731152611733566423735156752940862196207789268421290149440021485459294459776318958236812927820806688897 (-65566262537716659989294673/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2346611963728267609007946320039993213652813449652466143999679839934783912227515039429666045531680636671558446389174761453025595649900508152512840180803059820263347728584729545396043785364799532122952443708785525065450992583808239585506450900881537 (-13396672094571996988079193/3523150000000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 257 17 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 257 17 4 :=
  .split 1 true packedTree18_packet0 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 257 17 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3275303919517423677524075711933308335568998398481076856858406047347884429104072530785852564953828361788072602084370553679712776469803407636274092223531275409758738113109713636765333535292658703672844711988570373883747175384679894857964099368661252 (-132906875750965012553053563/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3197168907800878726197051046848596874537936346099492939045234988659826242621492438716981513809931714267679351075989038805518817045788929260558400033384463004233167658445491547123423739476860656259221900115064409627454503553352615904640693228986497 (-129736272142844263750856001/35231500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231311381733322182200087016899587514558142126967766642762911709041416877593308887333510133257042790344344283524971896662396288467059411556946949700005358343149819624331148177952313884595406863028940673543653054336223746905477143281431416368795777 (-131121726002999605589715939/35231500000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 257 17 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3314564771747318250313726686257408767682899787695790809280721532095216001331261538442233017806895077115740565482647596358362760495206875483888319889605085138663920216093166092166555731200457943274240671643054159075905990512699904918664570682957953 (-16812502526530378168268421/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3081452055098025042366468599042509784795741544842634114341592801023954585718286896049118696078731621473943851596003415350462719145208052972808195680209066142499265717419122144953827732707142895898805184164578284596373114277640419675334120988307585 (-735966589702494148623577077/193773250000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 257 17 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model_packet0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 257 17 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show tree_packet0=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S5CompactSplitPartTaGrouped4Support16 (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25003/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (25003/8000:ℚ) (100211/32000:ℚ) (100211/68211:ℚ) supportGrid310SharedP100211D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100211D32000N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0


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

private def supportWords_packet1 : Array ℕ := #[1047576309734944602843038390808478253238884519457383249050531632582316974687630479926573174004079055115138186776739202829749848919188471884671725530603229741975211726689518842289011125718462710258099844949287494210272597841109568688784094667918283380038861691656379450165628732514577356052234241118916343659009816510474630276446920878247352103278735663659383728804574270932536449857746542796458310729658993456359053,
  581416347682372388179754560303382265152194191867325640299501928780924504154406893618779865424105372207998944160762558175871188821293289786153605929590253436514020273765498491762480228348671695775274438965220432342308124801383544145708602170756234515103874323228901724242955848869558377879168260768170765118942578883056669736116826943008521111974066046227209685089015168130946291274457784546997094266851980050771063,
  594155253104336625108071380614483227685190065869932461944111081234699399745180737744533875323673247815270464660990810821679970098201815667929959407092528082200195073201440475066866566538255943791318018006916877635964080104117270595779335729174249534656859133827754384068725124743067718145675275909973350625417161864998235505101114148538561573812447975306554602631130609409024479784170687614228042485405455646753547,
  564854549817226541598538908593533155791150613811186748758105704682454448293013359552879214867199237724058069421804341878807786669700640938526472948231642495453346073239806209102876661404516452597946418506045860221589729942004169361546284272640321438687641396172422027149868609066656151125022595518798513234724234875531446644100753308409087646140914883618735859019497062121529101534440320405921288091767027864770317,
  590250181782038428168256506851232188626584257056963504008341721316340317461643663790829058542837275973513872285064599599827599259088704553936862491090588184159345784832522089605740277388272557640565278662226945970004653830382918301753439863027784822015208887271161736644143433481388533610976654523338752073198888523956799461780921064887682450647954485919186180595323893773567032775323054783205466846855170888464053,
  908284121041358547719822255703947322162163484425917897327938859934903223072730850143466867471947942610512840509877823767770427384310169416916609839941789999825566575684100121212930044663560355403369070161285122711460942322068953484847653342553803907936637444770473311646403841461064485483123211088976077308120441499816376363089424678296436763862881235151298758730276409052803940854840729671179920230374418922513629,
  879671057645193197289609518280428849358519207359473576980463724382759872760878628371221121813577853669931310646726432622300303420084591190937578176373922157476669852886789913028042623022495797125489280930265551896291095416384777835827909905880145187017855249298528757395330859396723759177354424007953657826955850491179792516146527337322804635798930678209574204577149496424482991488157610799549745574798258593390027,
  927380435209622706838586783506703189338637209768029056531714433472219550959715626389613560592400028666499747736954942204853160742864080831341761553690789613629655653675829268441997509927026909149819736254716206354814360920486436250463247360417694831998911097584888733769730196064705566485148593399152933757747561240692024572017915375495194093951518748749735195809546132329245857982492997475107868159371732431448662,
  627434715847842693856777673952410632639344578852258121256069618466917753659528896000096965588426528796079622977496137521894247069424652744335556205875508502298299300978965485209121838249477069004255431504778906174894073281725481524164694601475255741165806090037024489007768281127156442404411989535483724567497768695702668976839375564331407268050742666982103034496307112713046461136695888764692606629888922906686481,
  951060225972411660730599721082415960833066218860109369488833769718378558257776692973483531752909987375418824816739913010822021894515044044439245075811972152248499361300766867038225611665393736689309764250480176738864878507938986718515156925394642510403820427550742073785809762034093511399461801545100259092130856923328962446333870680082297991555015236273483662865362842511944079546395294048042891495521788236135222,
  838410458088766823997375195853171431718622291059408335828428628836310458083733096264574185608550549287399377790219326117118193537083533174571653494884675914901396803388122388004361553516017260011007277153302976195652135084475939332190086317260006409480108905763322220246732424214741084415376665692653033026382736510087691576259645435063033696618547045899826377306543430329302044469220653803841377816109162095288739,
  769214065532708807116779955365128748504737149799033990466412814821941023823737977067831536359122194342778873726819838603163627320994677551608851480487596610336899528151452673854071339397167666667043550741856593704606882765708562320181244959879461818426776152897400025484312187559281006705189573677038574101491021232705229995667462884025480255170351707301088173303705280532640890963939693412059832194341250118888060,
  11517157389747078103175578524071763127972039739536870368442006712675009792332531848075471901404796809404476518879522279809654069842113318392658596535977250143390467279033141159746553]

private def model_packet1 : ClippedChartReplay 64 199 16 4 where
  core := ⟨⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP100211D32000N64 (by decide) (100211/68211:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(42594919/100000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(3532273/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4111740683507/5000000000000:ℚ),(6586391/100000000:ℚ),(42594919/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273472637773/312500000000:ℚ),(16021029/50000000:ℚ),(6586391/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3584097594969/5000000000000:ℚ),(53147781/100000000:ℚ),(5659821/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3574071782469/5000000000000:ℚ),(15094459/50000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2909392332469/5000000000000:ℚ),(25404689/50000000:ℚ),(9038909/25000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3831827532469/5000000000000:ℚ),(15094459/50000000:ℚ),(15094459/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(26462279/100000000:ℚ),(25404689/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151726257469/5000000000000:ℚ),(25404689/50000000:ℚ),(26462279/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2610738916569/5000000000000:ℚ),(45848993/100000000:ℚ),(45848993/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3316316031201/5000000000000:ℚ),(10124787/25000000:ℚ),(10124787/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(80000000027/80000000000:ℚ),(3532273/50000000:ℚ),(24829733/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(70008995227/80000000000:ℚ),(16021029/50000000:ℚ),(1554967/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168195176917/10000000000000:ℚ),(53147781/100000000:ℚ),(664141/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(249519287773/312500000000:ℚ),(21170389/50000000:ℚ),(2323563/20000000:ℚ)⟩⟩]
  capPower := ![![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1017324736833/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1017324736833/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1017324736833/2500000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩],![⟨(1145957146429/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(26264355629/2000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(1145957146429/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1145957146429/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3313174386550337551167149866698236492766214028829359978451550834847045249006906604166768443533965196011359495747414945388550317220072338855530089576052248176572378447134981090715248765571625008541525404513784073411369938225978794588491616622752000 (-134443600977579144581473407/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3227833074517045636809885598296398791010856676515955120048613188108782021395437445806039937296135866087345992128119664279635739162771957627700237850312724622940508883565453638153384344087088801520481767168262185803458464264162913247135057362039040 (-130980579771151861994636157/35231500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313715693878243754936361279641516483917809925418105711891963716179430727211876464860319717174357285060576322263674036731832365648530938803171163880297225732117036412233730305274842636944201527125015378981089618663037045007384567727434286982246659 (-1075724527787081563641729/281852000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287148084341552099608997315080009482646544880343003700633554921412028197790374230867549167446041229040868281393396558287685070836859341095166426398688296132786658538323914764052119220835355708013318273585950182476175276610140445587209049600061569 (-133387491348387682453381737/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1345849867912446677172297780960735368615188403047644624869528661243888098826696265809793503280124513498485683251802148133222938048951045751203798803938843516742372317418249702058306255683577298205273893372317939728938410496917975592972708213281028 (-1477385103326158509035066883/387546500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2811984203742621346542931589555892569961102353094256437973506638150251644051101825185443967140582673818478652930048781859327192514802688043554211165625402863578161105747128006524338848866386022435398373269972976936783883755043135267306132616524032 (-738026137810696910969988801/193773250000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3262702648538918553171125950307301618608579706171044198572858240354216646386086163575628337935461013580319547465807615080104178103164250201979071608455411914093868162165029781571396747073622569896141839505206240026932021432721481045514022425735429 (-16549441807903556693910393/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289091888689530707426255924154317771473632092615590926036385702234940481851753176109231037675299800159749034268509218509075845722074635546808794847234198985488398177771440569476075233141210123914381145210833536441681778218615661759612954842935425 (-133466371577163109707362199/35231500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2650523625965231499308321785484187824272840953949391706671157186125617675104264600896938649225221206078001211867028479772637582588979334238880106833887879440522013991064308765392848871501216866411803855509331041462027307778993703213428988380578055 (-33291110626345503231856377/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2422804759959647698391009353853482028605333193469757417724196695661062555840538541477000891882404944770474867494611704403230142928936646826507442072774015387971775448179543105770485240589332566832420214928438758305233376090319356413423145688735873 (-1033409039807598149507181/275246093750000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1621543665181375346592681253733957044681242962613733652024837019321763889235557952868534319515416602367564769488133467449949304118780316528177860237080478395772346104211400981183867788964304393118637058829906679905258084809962265116525249534869769 (-2683732858022615191693881/704630000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1415611598645696728149730091866461334896656487380553511143900922164009915831104355028149890883918425410099143589627329684529399246420199581735627466469734091450226687799281875067638434202906176166140793612220040369052515696812594700122687125238026 (-4186900640205645024662631/1100984375000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3273184975602856213689314996013564565705642256297796436156660723150920189874643297020975435693262968950295649131952670563721567521163545058365832201839686993561960142817383547144435341120042482348853896737830959965933233460614037700562650344915211 (-66410445550847271251378679/17615750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2870905983044107749468456085881196728321222844135349711411525843441906051268022801881182047791378381608916775765929809599668599418052641298567840759237312509569537992659392659833721650414299451400464899269061546095270293859160859833986273421021313 (-721991717537085246034139769/193773250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3028183996674611631396385806671770627832290936274065209685772218951900735394295349854677701892313039118259486976941614858719667662309606449864430179103207739007563120589785924080187942866837640558831091274468177422724081624771031196889343331168385 (-366004954182871568099175327/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2438567034436377649106590116232436936069380276939751083903549205864850013863709767638479939085358913340307148996477065388258862670125401939792076705071088764636069669492242694672591491487396704423426968588873136748565151534836004538265071349620865 (-73112350593918555957719961/19377325000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2671993772890368685698363133470847625107723572570572372985906718303566780692249395829468945369129381829257846096374649713091644977015267451403618494400775080794038261229553468664492974051857590927475791495375056906627919623356660835310016640594176 (-133732477971066381001272189/35231500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3292887942421692825251557154370793120401178851251133113490811748233880757347630321359859610498327568787642381133003584124449652937143168715991332479798904516586294717018408912752001692303641120068709949428916647995028260563646144008194247724900608 (-133620411029470544726786901/35231500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266747580700401224298242901147857018729330537713661610254624239871241573222278052945384455549991206547217729585453530033536094928928621365783316727353438548406845397609859692739336334964283453267424530953104346088381732264939630868479177337102466 (-530238684549862503994977/140926000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1985143251159390445901421905791730741909501155842066739986389403985300502226180835935685459321462755961266754765915884397175737590531201966777688987896038272713706519553717455417020768471497181114148180637951365535053647361256084480120952154574978 (-33312838047614003726182929/8807875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340757108446091015103720275428284833369683828435966906176828988510215720577128030529578839618916847929348418047860520679306116063769530446611148975646655060056456563160223781739201250573878465890530001602179332656468548104527337791572022059417871 (-3346701548033704647627711/880787500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3301674197501992376016398516312129346799019690365035257085616262113791128817765040174193048283119817409908837313688618786462888061060646303312222083457587529940636239555514129247849321375951456976669428134771457816676210044002049859769910196154624 (-16747117398180174627891351/4403937500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291235342766525450332815176859186554402256118614820120824339050251738034815484040798461578825913967564086983916176638123240240598583701020289201719645261615944128300260672225307936958814227277942771960331418267398935736188109769204237578959634699 (-66776673807309009705689349/17615750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2784200020182037412017438284829621695590746583043397353229173855054760877865546075504996501209134081086492412026696370050337476982344633877334921764636610776013933214675206022438892370980109298553078604941487004721132932831301363263697215550501125 (-8369486204661025454614659/2201968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1727419101613788913870110610740355571530848138007492070555043465778240922284513430419768782238848871896121624548066883618871116960727143280569835619578711078576130737530563777293372828196065946676861137663642033449247008605737683857431444015542534 (-134278149478338747673149897/35231500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3226433182190112195910707314472210652050886538216401621147621284622065717838003169638198689654991237722016857655856654087161821323444141690052076921451697640408892948461475971050287058507433991162947178562407061072054937828056389584957691009909003 (-65461887598904531482987617/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314039561423003880459760657031112680276995237631333856840705301696133068196475022297646879351373207081776731937468674840197496136784125417034735760325741276285204641567812495933247051125262352468682086542448023544327778455492500747808490245792011 (-8404919182488665174981901/2201968750000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25003/8000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤199) (j : Fin n) :
    Fin 199 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough199 : ∀ j : Fin 7,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  have packed : ∀ j : Fin 7,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP100211D32000N64 (100211/68211:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough32_packet1 offset
    rwa [atIndex] at valid
  by_cases h64 : j.val<64
  · let offset : Fin 32 := ⟨j.val-32,by omega⟩
    have atIndex : supportIndex_packet1 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h96 : j.val<96
  · let offset : Fin 32 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough96_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 32 := ⟨j.val-96,by omega⟩
    have atIndex : supportIndex_packet1 96 (by decide) offset=j := by
      apply Fin.ext
      change 96+(j.val-96)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h160 : j.val<160
  · let offset : Fin 32 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough160_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet1 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h199 : j.val<199
  · let offset : Fin 7 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough199 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 199 16 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3313174386550337551167149866698236492766214028829359978451550834847045249006906604166768443533965196011359495747414945388550317220072338855530089576052248176572378447134981090715248765571625008541525404513784073411369938225978794588491616622752000 (-134443600977579144581473407/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3227833074517045636809885598296398791010856676515955120048613188108782021395437445806039937296135866087345992128119664279635739162771957627700237850312724622940508883565453638153384344087088801520481767168262185803458464264162913247135057362039040 (-130980579771151861994636157/35231500000000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 199 16 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3313715693878243754936361279641516483917809925418105711891963716179430727211876464860319717174357285060576322263674036731832365648530938803171163880297225732117036412233730305274842636944201527125015378981089618663037045007384567727434286982246659 (-1075724527787081563641729/281852000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3287148084341552099608997315080009482646544880343003700633554921412028197790374230867549167446041229040868281393396558287685070836859341095166426398688296132786658538323914764052119220835355708013318273585950182476175276610140445587209049600061569 (-133387491348387682453381737/35231500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1345849867912446677172297780960735368615188403047644624869528661243888098826696265809793503280124513498485683251802148133222938048951045751203798803938843516742372317418249702058306255683577298205273893372317939728938410496917975592972708213281028 (-1477385103326158509035066883/387546500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2811984203742621346542931589555892569961102353094256437973506638150251644051101825185443967140582673818478652930048781859327192514802688043554211165625402863578161105747128006524338848866386022435398373269972976936783883755043135267306132616524032 (-738026137810696910969988801/193773250000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false packedTree0_packet1 packedTree1_packet1

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree1OK_packet1⟩

private def packedTree3_packet1 : ClippedChartTree 199 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3262702648538918553171125950307301618608579706171044198572858240354216646386086163575628337935461013580319547465807615080104178103164250201979071608455411914093868162165029781571396747073622569896141839505206240026932021432721481045514022425735429 (-16549441807903556693910393/4403937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3289091888689530707426255924154317771473632092615590926036385702234940481851753176109231037675299800159749034268509218509075845722074635546808794847234198985488398177771440569476075233141210123914381145210833536441681778218615661759612954842935425 (-133466371577163109707362199/35231500000000000000000000:ℚ) true))

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 199 16 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2650523625965231499308321785484187824272840953949391706671157186125617675104264600896938649225221206078001211867028479772637582588979334238880106833887879440522013991064308765392848871501216866411803855509331041462027307778993703213428988380578055 (-33291110626345503231856377/8807875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2422804759959647698391009353853482028605333193469757417724196695661062555840538541477000891882404944770474867494611704403230142928936646826507442072774015387971775448179543105770485240589332566832420214928438758305233376090319356413423145688735873 (-1033409039807598149507181/275246093750000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1621543665181375346592681253733957044681242962613733652024837019321763889235557952868534319515416602367564769488133467449949304118780316528177860237080478395772346104211400981183867788964304393118637058829906679905258084809962265116525249534869769 (-2683732858022615191693881/704630000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1415611598645696728149730091866461334896656487380553511143900922164009915831104355028149890883918425410099143589627329684529399246420199581735627466469734091450226687799281875067638434202906176166140793612220040369052515696812594700122687125238026 (-4186900640205645024662631/1100984375000000000000000:ℚ) true)))

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3273184975602856213689314996013564565705642256297796436156660723150920189874643297020975435693262968950295649131952670563721567521163545058365832201839686993561960142817383547144435341120042482348853896737830959965933233460614037700562650344915211 (-66410445550847271251378679/17615750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2870905983044107749468456085881196728321222844135349711411525843441906051268022801881182047791378381608916775765929809599668599418052641298567840759237312509569537992659392659833721650414299451400464899269061546095270293859160859833986273421021313 (-721991717537085246034139769/193773250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3028183996674611631396385806671770627832290936274065209685772218951900735394295349854677701892313039118259486976941614858719667662309606449864430179103207739007563120589785924080187942866837640558831091274468177422724081624771031196889343331168385 (-366004954182871568099175327/96886625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2438567034436377649106590116232436936069380276939751083903549205864850013863709767638479939085358913340307148996477065388258862670125401939792076705071088764636069669492242694672591491487396704423426968588873136748565151534836004538265071349620865 (-73112350593918555957719961/19377325000000000000000000:ℚ) true))))

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 199 16 4 :=
  .split 2 true packedTree5_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 199 16 4 :=
  .split 0 true packedTree2_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 199 16 4 :=
  .leaf (decodeClippedLeaf 16 2671993772890368685698363133470847625107723572570572372985906718303566780692249395829468945369129381829257846096374649713091644977015267451403618494400775080794038261229553468664492974051857590927475791495375056906627919623356660835310016640594176 (-133732477971066381001272189/35231500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3292887942421692825251557154370793120401178851251133113490811748233880757347630321359859610498327568787642381133003584124449652937143168715991332479798904516586294717018408912752001692303641120068709949428916647995028260563646144008194247724900608 (-133620411029470544726786901/35231500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3266747580700401224298242901147857018729330537713661610254624239871241573222278052945384455549991206547217729585453530033536094928928621365783316727353438548406845397609859692739336334964283453267424530953104346088381732264939630868479177337102466 (-530238684549862503994977/140926000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1985143251159390445901421905791730741909501155842066739986389403985300502226180835935685459321462755961266754765915884397175737590531201966777688987896038272713706519553717455417020768471497181114148180637951365535053647361256084480120952154574978 (-33312838047614003726182929/8807875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340757108446091015103720275428284833369683828435966906176828988510215720577128030529578839618916847929348418047860520679306116063769530446611148975646655060056456563160223781739201250573878465890530001602179332656468548104527337791572022059417871 (-3346701548033704647627711/880787500000000000000000:ℚ) true)))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 199 16 4 :=
  .leaf (decodeClippedLeaf 16 3301674197501992376016398516312129346799019690365035257085616262113791128817765040174193048283119817409908837313688618786462888061060646303312222083457587529940636239555514129247849321375951456976669428134771457816676210044002049859769910196154624 (-16747117398180174627891351/4403937500000000000000000:ℚ) true)

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 199 16 4 :=
  .split 2 true packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false packedTree9_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3291235342766525450332815176859186554402256118614820120824339050251738034815484040798461578825913967564086983916176638123240240598583701020289201719645261615944128300260672225307936958814227277942771960331418267398935736188109769204237578959634699 (-66776673807309009705689349/17615750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2784200020182037412017438284829621695590746583043397353229173855054760877865546075504996501209134081086492412026696370050337476982344633877334921764636610776013933214675206022438892370980109298553078604941487004721132932831301363263697215550501125 (-8369486204661025454614659/2201968750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1727419101613788913870110610740355571530848138007492070555043465778240922284513430419768782238848871896121624548066883618871116960727143280569835619578711078576130737530563777293372828196065946676861137663642033449247008605737683857431444015542534 (-134278149478338747673149897/35231500000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3226433182190112195910707314472210652050886538216401621147621284622065717838003169638198689654991237722016857655856654087161821323444141690052076921451697640408892948461475971050287058507433991162947178562407061072054937828056389584957691009909003 (-65461887598904531482987617/17615750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314039561423003880459760657031112680276995237631333856840705301696133068196475022297646879351373207081776731937468674840197496136784125417034735760325741276285204641567812495933247051125262352468682086542448023544327778455492500747808490245792011 (-8404919182488665174981901/2201968750000000000000000:ℚ) true))

private theorem packedTree15OK_packet1 : packedTree15_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16_packet1 : ClippedChartTree 199 16 4 :=
  .split 2 true packedTree14_packet1 packedTree15_packet1

private theorem packedTree16OK_packet1 : packedTree16_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet1,packedTree15OK_packet1⟩

private def packedTree17_packet1 : ClippedChartTree 199 16 4 :=
  .split 0 true packedTree13_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.checkList model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 199 16 4 :=
  .split 1 true packedTree8_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.checkList model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree17OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  rw [show tree_packet1=packedTree18_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree18OK_packet1

private theorem numeric310Signed330TailsG0S5CompactSplitPartTbiGrouped4Support16 (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25003/8000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25003/8000:ℚ) (100211/32000:ℚ) (100211/68211:ℚ) supportGrid310SharedP100211D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP100211D32000N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (25003/8000 : ℝ)≤p) (hU : p≤(100211/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(8006942047/7046300000:ℚ),(924517999917/387546500000:ℚ),(877/1250:ℚ),(1241486633507/5000000000000:ℚ),(1729199630963/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S5CompactSplitPartTaGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S5CompactSplitPartTbiGrouped4Support16⟩

#print axioms solution
