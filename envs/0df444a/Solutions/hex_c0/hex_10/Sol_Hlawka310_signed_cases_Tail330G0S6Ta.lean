-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S6Ta
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:07:03.695024+00:00
-- url     : https://prove2.me/submissions/0fe5b816-57a5-42bd-ab5b-32f88ee1017b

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

private def gridExponents310SharedP10041D3200N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114878601271, 10114878601274), (10230174524075, 10230174524078), (10345886056745, 10345886056748),
  (10462011507674, 10462011507677), (10578549204925, 10578549204928), (10695497495857, 10695497495860), (10812854746760, 10812854746763),
  (10930619342501, 10930619342504), (11048789686172, 11048789686175), (11167364198759, 11167364198762), (11286341318810, 11286341318813),
  (11405719502113, 11405719502116), (11525497221388, 11525497221391), (11645672965977, 11645672965980), (11766245241551, 11766245241554),
  (11887212569821, 11887212569824), (12008573488251, 12008573488254), (12130326549787, 12130326549790), (12252470322585, 12252470322588),
  (12375003389750, 12375003389753), (12497924349081, 12497924349084), (12621231812817, 12621231812820), (12744924407398, 12744924407401),
  (12869000773221, 12869000773224), (12993459564412, 12993459564415), (13118299448596, 13118299448599), (13243519106673, 13243519106676),
  (13369117232606, 13369117232609), (13495092533202, 13495092533205), (13621443727912, 13621443727915), (13748169548620, 13748169548623),
  (13875268739451, 13875268739454), (14002740056574, 14002740056577), (14130582268013, 14130582268016), (14258794153462, 14258794153465),
  (14387374504101, 14387374504104), (14516322122423, 14516322122426), (14645635822055, 14645635822058), (14775314427591, 14775314427594),
  (14905356774425, 14905356774428), (15035761708587, 15035761708590), (15166528086586, 15166528086589), (15297654775249, 15297654775252),
  (15429140651573, 15429140651576), (15560984602573, 15560984602576), (15693185525132, 15693185525135), (15825742325864, 15825742325867),
  (15958653920968, 15958653920971), (16091919236089, 16091919236092), (16225537206188, 16225537206191), (16359506775404, 16359506775407),
  (16493826896927, 16493826896930), (16628496532870, 16628496532873), (16763514654142, 16763514654145), (16898880240329, 16898880240332),
  (17034592279570, 17034592279573), (17170649768443, 17170649768446), (17307051711845, 17307051711848), (17443797122883, 17443797122886),
  (17580885022759, 17580885022762), (17718314440663, 17718314440666), (17856084413667, 17856084413670), (17994193986615, 17994193986618),
  (18132642212025, 18132642212028), (18271428149985, 18271428149988), (18410550868055, 18410550868058), (18550009441166, 18550009441169),
  (18689802951529, 18689802951532), (18829930488538, 18829930488541), (18970391148678, 18970391148681), (19111184035433, 19111184035436),
  (19252308259201, 19252308259204), (19393762937201, 19393762937204), (19535547193390, 19535547193393), (19677660158378, 19677660158381),
  (19820100969344, 19820100969347), (19962868769956, 19962868769959), (20105962710290, 20105962710293), (20249381946751, 20249381946754),
  (20393125641995, 20393125641998), (20537192964853, 20537192964856), (20681583090257, 20681583090260), (20826295199166, 20826295199169),
  (20971328478493, 20971328478496), (21116682121034, 21116682121037), (21262355325399, 21262355325402), (21408347295940, 21408347295943),
  (21554657242689, 21554657242692), (21701284381284, 21701284381287), (21848227932912, 21848227932915), (21995487124235, 21995487124238),
  (22143061187335, 22143061187338), (22290949359646, 22290949359649), (22439150883897, 22439150883900), (22587665008047, 22587665008050),
  (22736490985228, 22736490985231), (22885628073688, 22885628073691), (23035075536729, 23035075536732), (23184832642655, 23184832642658),
  (23334898664713, 23334898664716), (23485272881039, 23485272881042), (23635954574604, 23635954574607), (23786943033162, 23786943033165),
  (23938237549195, 23938237549198), (24089837419862, 24089837419865), (24241741946949, 24241741946952), (24393950436820, 24393950436823),
  (24546462200364, 24546462200367), (24699276552950, 24699276552953), (24852392814376, 24852392814379), (25005810308827, 25005810308830),
  (25159528364820, 25159528364823), (25313546315167, 25313546315170), (25467863496924, 25467863496927), (25622479251351, 25622479251354),
  (25777392923862, 25777392923865), (25932603863988, 25932603863991), (26088111425332, 26088111425335), (26243914965526, 26243914965529),
  (26400013846192, 26400013846195), (26556407432898, 26556407432901), (26713095095121, 26713095095124), (26870076206206, 26870076206209),
  (27027350143327, 27027350143330), (27184916287448, 27184916287451), (27342774023286, 27342774023289), (27500922739273, 27500922739276),
  (27659361827520, 27659361827523)
]

private def supportGrid310SharedP10041D3200N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP10041D3200N128[i.val]!⟩

private theorem supportGridValid310SharedP10041D3200N128 : supportGrid310SharedP10041D3200N128.Valid (10041/6841:ℚ) (10041/6841:ℚ) := by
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

private def supportWords : Array ℕ := #[440268859081553189604449586734547044847080056530125874518378317969259352777063974549010050253629250425236856595791272340328530351675102983329892402000122625218152799769997810355136768595877971589839144919820856941381158027961135257834680803488426926478679670281440685526600730584274029740566253888886952366007986460592720583829295075934918273628927473423378537056739366683676991884362057535039305961341246070373752,
  799715511282377755884013810167600219118289105389173351518752449531692312385693194824071487963782167378007135562532794157106900409685852762149915197872443180382565546186488287753605369587228192341800416692281312816661022620382502345933650297645374805499700291705608078689382406509280146536475938853497474547567876410450386101952821649245690615333590164986286191754328802356107976755544720586413247877382571870503502,
  897003307970102948034067034490177166724933184375937368640368209913660668594785037587095863870334299851689235038946088094637187334406088559196842985867954246905228207022428464376478545863735451114570511654058434288824855153838711462888400030421976417474047890776467634624035510289732924703210038329608076309462962389592356835122827584256250534963151763147257494646677881550828941196280387735575858246553721295765515,
  482998062615599114754138041452747631470637591953797309622847893430147866579685283878898053292940750657821353930805172686912871680262096021009558308689157561847820313545195889607947376038041859213869007887311186806023956965727342676726857020743129240331040676555084400101192263141102362843912193587349645374136650397813039949542743575819736637951499032743559330705984037287032405310414041227659134122721013310716886,
  481315962964425415836363066481023093259420619713951514225320390265499415993441576047702700377345423625146396722530919546601922206759117357219813510399095073273506468238811244975370609772439463920014167804010551232820231219450089599646433857836298082035536544954562966402372893663380108234397094529141122761337740930042370332626258240386540746425883717131438063417299688615478784163050992445348238504512646419055304,
  717953933116796179801511382267321472940246104291126534680172590865880086444058893058261605477408882932406566308864117583148629854981322637406527088953715362445765984279811313064221834803505196387110608971853614646560385507722309399086054799084262106761779885437008777981471606014468216323549798075547394643464396872980213821313410951088938324388380392269100585899991331784167497616156609579943666937402096492607244,
  468320905843904560219604042655198481117137558636281204612598381697813072069380182710812999138569280184854094428446578442130577117042298058840794113622172160327128604732414029848072850192895885750307259944915213041767155772467535986197310915948393234152923943492959430341609542585614804175602955168461492982826958539833845805057048851847134371378471226963214791790755219953965291746792806349765582709197357256384599,
  725643952664062637079614192592458605438770851233384895390067833360340607086196938360363774550899108647887769618599845129448463128251363538348186621893880695707476246831218256977863503727849017538083979416281130899721969537704115596079732899120363552208742144575931033048531003727985289050043616784927650932360467059330456927967468994970986646699083804822363481132104570087664292378476005050038388502051524869519089,
  938854905792755250780619189251244818354442762773949924960291358059581956085097639392968736355214703613975774745638042169665173871411408652080699897167378114866638103424499876812622888879277695985771754995158466933380693725480835038102690119831911901732207231424256364225841080900101175840678008867007629118080964431767152278889741885292558659383663578213585607029933916817133950813435367818195445048540704990437139,
  997225122297019611685811031670815555285121428386538928462215527202407009593236279476710209622601080969630046096815082951249144054785459892124037403623028591505932932883543231466754209206544508010948032239926698623191498646268065000803568178905328136155228603403016716421289682979457253300567434480452039754903804316222278665893481769082739367774010356485268516581609480923729442492146890208105166285552209941192692,
  881596180220209742977615436232532292425751822599728499654219214041299175491568119967429700759128460147784185610873479043353696774238545660006597267566509687340396737824777462781846872942548618650051636309808485930793915468866450035051235504378142664740058242929957753542377263246780468949616949357169873954277536159583648618080373710035591528686247120962568649951846382302565826961661852941851224673964163334629601,
  674725468933176145461391374840523077886497768025803835202806935805983711870333632081946745317585398652140089988348537622656888668922742412438642826300419185876674996582345631524240382316281013939243985825531859671188079303381188029905856855728108099660421123826919164553382109065494677413080867879682347822777984522163803212186307808023537953824253281391982173618803299574066050349933263571596997475963950368498252,
  397353776471980494769197245330754568150763444096499415565493364841492970905050722192442232797489851965835233998276683363964252674871810907221855007525457173206552440691254596093006204787133696325730649355135173895936773032616300474923649537935151751862698232881870335228673696726313872286829161340872418159750634138600706128791944333220580126611023406652285542988846008726640100179923748186860014591943740213592567,
  1071057651182818284935524102769332467923173469609071306200826562574983881778435841958744080195727045402000644836298218286618153713487151527583759225711906441544952681958021431124866993609169269626352256215034525683085562664267195929744162665105878299410139029534036075390728085674183656599000961666098737582783365675284024505224652202451359904169242226890354620747889816374338561356216377411769008831397940926808704,
  917180675895621587255075103110210521437306869406139311188992447519053972525162590850976630057955041081656924192429046659209048533619410159566802573590711505876099553097249453275424332386312275053467381491783599191162791192734687186687249555960094504516290377000633361921934329256439135457375653256803267470691334254155119543539106148941869049212813679029008819490322230943054290648359651091139040986460890618401512,
  122249792938921222377639542861068041784649591932582511449333820228085335538350470720078936883577543841077831225597024620313392749816650765422615220077370438]

private def model : ClippedChartReplay 128 246 17 4 where
  core := ⟨⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP10041D3200N128 (by decide) (10041/6841:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(827833/50000000:ℚ),(827833/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865865899121/5000000000000:ℚ),(6193197/50000000:ℚ),(410311/25000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(827833/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4865865899121/5000000000000:ℚ),(6962677/100000000:ℚ),(6193197/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(827833/50000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4865865899121/5000000000000:ℚ),(6193197/50000000:ℚ),(6962677/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(5625461/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(6547173/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(23494623/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(30115237/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(50768909/100000000:ℚ),(36101863/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1658550709513/2500000000000:ℚ),(40442073/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000001323/5000000000000:ℚ),(702103/10000000:ℚ),(1548423/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000001323/5000000000000:ℚ),(1548423/6250000:ℚ),(1548423/6250000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(130194516777/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(130194516777/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 246 17 4 :=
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
  (.leaf (decodeClippedLeaf 16 3317989760895063206903402577892294639814005055656643701736863988079615943093742307359548473394426416843377236913069537242243074122692636652464156173388352412240301345938267527765057534821797639189694812750419742687270763421067815720389687670538496 (-18549699083869821182385507/4853970312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312885734456801688259986585806810354218041126648656857597534648246543726390587512176841138415221314534643168330199537833394128198593083203643639019286572486925804994802022643839878615580158773519592894331198743680895022882476328090084558649753856 (-74084654919543851242530393/19415881250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3318355980750243684386171225752667284738643418119016785796129055668686534923753381113412205080593156454684348165499509775622126144034435847114245127187348621359393831844970268445738145839576257989501702195779191019072796675720039695628618754490624 (-37103492450414124523603347/9707940625000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3317972048981725807795448117391162209483739967427456252797627930117061286368884858191906605238023657911174739317083418687573338553992163738452310926360457907690245279852039014741022947576573552924749606054893264144427995930026046561816697265139840 (-18549599549651099897794317/4853970312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313323661514066975851319308466662768999611651881239633993002746916868255368258300025519952228634032578227454084126747113660479603538920613885685075390339783022402473117369288578706715423771680129632358069638754904891228706642395526115968601358593 (-18523612222138008719407329/4853970312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3318331444540885195882579213130590312879779321099791149335762643463678382074961903794305284280623202695688514662282979635987792485193017188677544394120232842497238076755585173433634606271560883405423286115276064294753177286589100012288669538267264 (-7420643661025016322344739/1941588125000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3303991072048104799623151896279494163604364797962894314863101208238026499032577388243463813026873571969900714838413863667336545914331052227865841663379427027829935101712978865779588003854951547516818490621337795009127154994690568206329338475380994 (-36942873666405959757193347/9707940625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3323210269210449045184891185802324137086209105914682276703464551964470071223878915363376473333026819300877380470950613408739049591210913539551353399894624955720578809075650493988570195303817137520463597768509595550082772416030676356870484960280834 (-74315540483787165019014477/19415881250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3318664506652421221800273054831269473413999484071831840366710893141458118332280532106338511456705957464393164003142113023771773509060253864633913283674550798122158848673945990735744677500115063418100960589029593427049971703087438417140149474013314 (-37106941537531745690821083/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312022981948753805607024879287580556336241733678050164174395164799593100993374273172812180495063863961614817869691361504043247994080992429372175437720630399138389212801772377175144475168144759295369980454240988155860300043001338226928227175424130 (-7406536184930080897295511/1941588125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313508568679922906798926569447154632357372158435542978967068895359858623802658044510593141826111391666667124168643091606059680370963459637404068614628823157977208222860791631923843594383650867363362054454836949254629226166254108255664665399460099 (-231558085128795053378973/60674628906250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308682541140263008227140686045844470010103035785796831444974842994389097320237388748142341075365814544564245905974260424394393624354785241597816789472346701603001488610360219149362882430931471250069084530318510161800309116915961330115150704566402 (-36995330504464846576298013/9707940625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3292267504516258149251970794332472247445605074348457398559125915400385473235382014956735628107827664958228583151748617903032935069613103803146115358570048929267828928441304636640383745847994583194902325046094926575015847887569457720475879444906243 (-73623578201473630510945059/19415881250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3309070405995419275816103244948015192609943665087858743191402479551203912429050270426392933111493888256246108607206246859947835448423958529348951260975119827690299003106145235506391850515835134305761670941097861234662793102461404332093880647716994 (-73999336041932280257051301/19415881250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3322844179589924914632926624826072542603329446594255816323018572748727473036937895744910784978169423565770863214191559659015148696099630129030095960620824005322705008211238728513534410204560702450812163383611486945441519875322155786461710702936324 (-74307353069607738240697449/19415881250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3321412952804542689357308595313938020258703922892581539805982322785422730452023978636378944014088347418186278605911864285782605984612875491614902009692933687942183612144932808253052317617234090479675943076487193568441604874133736649892578557231364 (-18568836552795469217267343/4853970312500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3283314496981273512864837962348681975392247338079990336495155470650805897513522060374698813259322984950415489775166227259656374454080783685118485377800531897177943372038200060426787528700618681823294817052006074845586418513041041908831137500283009 (-14684673470379655581010479/3883176250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291592941087419989490978273485475542885437811388278266918726773170317596319627438084305832593282031263470087942033224470966605987750760005131665748078082153179574169647130783182127200926678472267658144042567234565800644831772043042973024066273543 (-73608494305364378123464509/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2619545359303571504804083762674951834077342185699993441302205900388343617558850719516637559466723580201696395189653887967328687481425147782967000301114319392852958801493233177911763486756721461757564498583954992948767780778514925709116159476957447 (-371237935276531823788099461/97079406250000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250205356910475628203088121323886588232003624518345383359455110560455559924991218675414775929550751276296371834131084345239645255953321230324412762164923742058724583490483537558268004163367302674824902492143665072106093778229405818410118951415938 (-72682960936782459610115727/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243274450799193679718223637800665985752325526845932032312615701650627329510754667245544297299443756506833777660148039069732788753765917219423229551983532880820199837172153507908434242189358379756283809808113156312626300855321555452953887370137729 (-72527968281417318194456193/19415881250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3265752301405499751502931496050935918322607610369492843667521019878468188848541655502044891287842948978218629286725233081941844081006774678400609725992827933715603377737955207847761846381645781558235203053516490255997272841861255678904862931841153 (-36515315632122213348711561/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394247529522682698956259033838556517654883712536249196823697703723460999043800729763467359478949611551382463014244351746915955317065342556137553552750424375463133356237206176158265776928568105420693638369683787494302667070781186518604325472370817 (-592776342614091410694686769/155327050000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3311452528104634383812645504336166789409856156124110650700144041028812111432510322045272688701653837616873746082458547386282382283340534382974704872562593828778635663537092632651240272964195455504425098791727493653779038236633605698255686374326532 (-37026302433175242598575963/9707940625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3256812108960753402824179252277941351292482966554284825943876051327135292414191843197366228855009998626657694091803994422890818251739290588579552843974334620497252915141900572154923765206113821741032220422857159888917214531136372128975157445329156 (-36415352102600041445618463/9707940625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3312202315071294442949227430364921330851119178479319897453311411665896832805186940213189808771374947417900025162295102439167834886151255298764233349673801699882726523806951842297926390591797152124768418128873274086298782416752400747127614393364740 (-1185109988974097784984362433/310654100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3245602838088974391597482074467360372318204114326479938582052770074253306696128100429405650151253161646895809765776114395428045391598944509658093810369201915055693052167022824400086986884506922037777925844891949710984265452212922544094058607337601 (-36290018910268277571949701/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2642287403934850001645215278675775740062769268100871153533852586710410001065990458317981422279426112328176361502347308726373247565755750312469976113124228311690436973014648944464525473640107594109811265050035846087041035545829219607000201781637383 (-2974437962026385045603652873/776635250000000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3181433852367439955355680270835782054811850102593068496518924333075087254116684543301896839425851861517257788936930493145887710637844648298158008069925741194616041508791903496873000554731636334938425461433672458890040356858292289698986430513754241 (-583800974281093149177261261/155327050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3241957960746533200133380579740171127317159380584127562718980743551704605953758781434366083524141064381147554046256390598458874243385953831250831097200740690932467918230364149933125498452544608404931761973226135757353178666965922948551558750949505 (-72498529348746188544789321/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2212195185487029743177868988287091352558179363769226586316965439044389704846545002797236259892048540640610612824304785774089121048748513092840409452789482520001426246018561231841339941025425356367376588814610621224205066581145033013302618603167873 (-370262054357382317937299871/97079406250000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3288377265080232266730437218675218913701578273549731737179350896717505617149097329790623389976369121434338778670912670291951841456119835439441116676718148435943428434641269021407921023989886037760007153302273159940719697174376324978965591993942276 (-14707317031086536657253267/3883176250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3207468177031089390547438964129804038368638611975084916525668157560680399130790656940012335159624705493890028669529204830909412805094693784755300148330864449827419647224097447354431590436069230104210351375690323806922637255594035935032135625068673 (-35863623981664356644782473/9707940625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3235316462089796098095009843846013699918469520160266447112865526400252189572206433175647585922874143873203620288078789931255434707152628418351298993127190689311083592794932321453648418497836162309522481018079674178233416127232223528144427586719873 (-36175003470188115813748071/9707940625000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3325223931428384343683980216193950353426666958937194274634229157237789287276294464387080843969925965483506525025504204640322117734332873419843459819892712918139048798829837047301340168606238377404289765057132315895917540019449883822080053747269761 (-74360569430299839737098149/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3123242012270902924244090832619301661876743394056502482625511608617315645374276930361039780527185376345540270787581100323278485191317376719653908030373051141396006661070377379830741069463265483333246163963861226028734217085515103462229063027159169 (-5917234258771278782126779167/1553270500000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (100211/32000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤246) (j : Fin n) :
    Fin 246 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough246 : ∀ j : Fin 22,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 22,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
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
  by_cases h246 : j.val<246
  · let offset : Fin 22 := ⟨j.val-224,by omega⟩
    have atIndex : supportIndex 224 (by decide) offset=j := by
      apply Fin.ext
      change 224+(j.val-224)=j.val
      omega
    have valid := supportThrough246 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 246 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3317989760895063206903402577892294639814005055656643701736863988079615943093742307359548473394426416843377236913069537242243074122692636652464156173388352412240301345938267527765057534821797639189694812750419742687270763421067815720389687670538496 (-18549699083869821182385507/4853970312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312885734456801688259986585806810354218041126648656857597534648246543726390587512176841138415221314534643168330199537833394128198593083203643639019286572486925804994802022643839878615580158773519592894331198743680895022882476328090084558649753856 (-74084654919543851242530393/19415881250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3318355980750243684386171225752667284738643418119016785796129055668686534923753381113412205080593156454684348165499509775622126144034435847114245127187348621359393831844970268445738145839576257989501702195779191019072796675720039695628618754490624 (-37103492450414124523603347/9707940625000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 246 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3317972048981725807795448117391162209483739967427456252797627930117061286368884858191906605238023657911174739317083418687573338553992163738452310926360457907690245279852039014741022947576573552924749606054893264144427995930026046561816697265139840 (-18549599549651099897794317/4853970312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313323661514066975851319308466662768999611651881239633993002746916868255368258300025519952228634032578227454084126747113660479603538920613885685075390339783022402473117369288578706715423771680129632358069638754904891228706642395526115968601358593 (-18523612222138008719407329/4853970312500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3318331444540885195882579213130590312879779321099791149335762643463678382074961903794305284280623202695688514662282979635987792485193017188677544394120232842497238076755585173433634606271560883405423286115276064294753177286589100012288669538267264 (-7420643661025016322344739/1941588125000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 246 17 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 246 17 4 :=
  .leaf (decodeClippedLeaf 16 3303991072048104799623151896279494163604364797962894314863101208238026499032577388243463813026873571969900714838413863667336545914331052227865841663379427027829935101712978865779588003854951547516818490621337795009127154994690568206329338475380994 (-36942873666405959757193347/9707940625000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 246 17 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 246 17 4 :=
  .leaf (decodeClippedLeaf 16 3323210269210449045184891185802324137086209105914682276703464551964470071223878915363376473333026819300877380470950613408739049591210913539551353399894624955720578809075650493988570195303817137520463597768509595550082772416030676356870484960280834 (-74315540483787165019014477/19415881250000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 246 17 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 246 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3318664506652421221800273054831269473413999484071831840366710893141458118332280532106338511456705957464393164003142113023771773509060253864633913283674550798122158848673945990735744677500115063418100960589029593427049971703087438417140149474013314 (-37106941537531745690821083/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3312022981948753805607024879287580556336241733678050164174395164799593100993374273172812180495063863961614817869691361504043247994080992429372175437720630399138389212801772377175144475168144759295369980454240988155860300043001338226928227175424130 (-7406536184930080897295511/1941588125000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313508568679922906798926569447154632357372158435542978967068895359858623802658044510593141826111391666667124168643091606059680370963459637404068614628823157977208222860791631923843594383650867363362054454836949254629226166254108255664665399460099 (-231558085128795053378973/60674628906250000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3308682541140263008227140686045844470010103035785796831444974842994389097320237388748142341075365814544564245905974260424394393624354785241597816789472346701603001488610360219149362882430931471250069084530318510161800309116915961330115150704566402 (-36995330504464846576298013/9707940625000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 246 17 4 :=
  .leaf (decodeClippedLeaf 16 3292267504516258149251970794332472247445605074348457398559125915400385473235382014956735628107827664958228583151748617903032935069613103803146115358570048929267828928441304636640383745847994583194902325046094926575015847887569457720475879444906243 (-73623578201473630510945059/19415881250000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 246 17 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 246 17 4 :=
  .leaf (decodeClippedLeaf 16 3309070405995419275816103244948015192609943665087858743191402479551203912429050270426392933111493888256246108607206246859947835448423958529348951260975119827690299003106145235506391850515835134305761670941097861234662793102461404332093880647716994 (-73999336041932280257051301/19415881250000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 246 17 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 246 17 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 246 17 4 :=
  .leaf (decodeClippedLeaf 16 3322844179589924914632926624826072542603329446594255816323018572748727473036937895744910784978169423565770863214191559659015148696099630129030095960620824005322705008211238728513534410204560702450812163383611486945441519875322155786461710702936324 (-74307353069607738240697449/19415881250000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 246 17 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 246 17 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3321412952804542689357308595313938020258703922892581539805982322785422730452023978636378944014088347418186278605911864285782605984612875491614902009692933687942183612144932808253052317617234090479675943076487193568441604874133736649892578557231364 (-18568836552795469217267343/4853970312500000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3283314496981273512864837962348681975392247338079990336495155470650805897513522060374698813259322984950415489775166227259656374454080783685118485377800531897177943372038200060426787528700618681823294817052006074845586418513041041908831137500283009 (-14684673470379655581010479/3883176250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3291592941087419989490978273485475542885437811388278266918726773170317596319627438084305832593282031263470087942033224470966605987750760005131665748078082153179574169647130783182127200926678472267658144042567234565800644831772043042973024066273543 (-73608494305364378123464509/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2619545359303571504804083762674951834077342185699993441302205900388343617558850719516637559466723580201696395189653887967328687481425147782967000301114319392852958801493233177911763486756721461757564498583954992948767780778514925709116159476957447 (-371237935276531823788099461/97079406250000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 246 17 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 246 17 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3250205356910475628203088121323886588232003624518345383359455110560455559924991218675414775929550751276296371834131084345239645255953321230324412762164923742058724583490483537558268004163367302674824902492143665072106093778229405818410118951415938 (-72682960936782459610115727/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243274450799193679718223637800665985752325526845932032312615701650627329510754667245544297299443756506833777660148039069732788753765917219423229551983532880820199837172153507908434242189358379756283809808113156312626300855321555452953887370137729 (-72527968281417318194456193/19415881250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3265752301405499751502931496050935918322607610369492843667521019878468188848541655502044891287842948978218629286725233081941844081006774678400609725992827933715603377737955207847761846381645781558235203053516490255997272841861255678904862931841153 (-36515315632122213348711561/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2394247529522682698956259033838556517654883712536249196823697703723460999043800729763467359478949611551382463014244351746915955317065342556137553552750424375463133356237206176158265776928568105420693638369683787494302667070781186518604325472370817 (-592776342614091410694686769/155327050000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 246 17 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 246 17 4 :=
  .leaf (decodeClippedLeaf 16 3311452528104634383812645504336166789409856156124110650700144041028812111432510322045272688701653837616873746082458547386282382283340534382974704872562593828778635663537092632651240272964195455504425098791727493653779038236633605698255686374326532 (-37026302433175242598575963/9707940625000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 246 17 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3256812108960753402824179252277941351292482966554284825943876051327135292414191843197366228855009998626657694091803994422890818251739290588579552843974334620497252915141900572154923765206113821741032220422857159888917214531136372128975157445329156 (-36415352102600041445618463/9707940625000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3312202315071294442949227430364921330851119178479319897453311411665896832805186940213189808771374947417900025162295102439167834886151255298764233349673801699882726523806951842297926390591797152124768418128873274086298782416752400747127614393364740 (-1185109988974097784984362433/310654100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3245602838088974391597482074467360372318204114326479938582052770074253306696128100429405650151253161646895809765776114395428045391598944509658093810369201915055693052167022824400086986884506922037777925844891949710984265452212922544094058607337601 (-36290018910268277571949701/9707940625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2642287403934850001645215278675775740062769268100871153533852586710410001065990458317981422279426112328176361502347308726373247565755750312469976113124228311690436973014648944464525473640107594109811265050035846087041035545829219607000201781637383 (-2974437962026385045603652873/776635250000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 246 17 4 :=
  .split 2 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 246 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3181433852367439955355680270835782054811850102593068496518924333075087254116684543301896839425851861517257788936930493145887710637844648298158008069925741194616041508791903496873000554731636334938425461433672458890040356858292289698986430513754241 (-583800974281093149177261261/155327050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3241957960746533200133380579740171127317159380584127562718980743551704605953758781434366083524141064381147554046256390598458874243385953831250831097200740690932467918230364149933125498452544608404931761973226135757353178666965922948551558750949505 (-72498529348746188544789321/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2212195185487029743177868988287091352558179363769226586316965439044389704846545002797236259892048540640610612824304785774089121048748513092840409452789482520001426246018561231841339941025425356367376588814610621224205066581145033013302618603167873 (-370262054357382317937299871/97079406250000000000000000:ℚ) true)))

private theorem packedTree22OK : packedTree22.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 246 17 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 246 17 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 246 17 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3288377265080232266730437218675218913701578273549731737179350896717505617149097329790623389976369121434338778670912670291951841456119835439441116676718148435943428434641269021407921023989886037760007153302273159940719697174376324978965591993942276 (-14707317031086536657253267/3883176250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3207468177031089390547438964129804038368638611975084916525668157560680399130790656940012335159624705493890028669529204830909412805094693784755300148330864449827419647224097447354431590436069230104210351375690323806922637255594035935032135625068673 (-35863623981664356644782473/9707940625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3235316462089796098095009843846013699918469520160266447112865526400252189572206433175647585922874143873203620288078789931255434707152628418351298993127190689311083592794932321453648418497836162309522481018079674178233416127232223528144427586719873 (-36175003470188115813748071/9707940625000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 246 17 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3325223931428384343683980216193950353426666958937194274634229157237789287276294464387080843969925965483506525025504204640322117734332873419843459819892712918139048798829837047301340168606238377404289765057132315895917540019449883822080053747269761 (-74360569430299839737098149/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3123242012270902924244090832619301661876743394056502482625511608617315645374276930361039780527185376345540270787581100323278485191317376719653908030373051141396006661070377379830741069463265483333246163963861226028734217085515103462229063027159169 (-5917234258771278782126779167/1553270500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 246 17 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 246 17 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  rw [show tree=packedTree28 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree28OK

private theorem numeric310Signed330TailsG0S6CompactSplitPartTaGrouped4Support16 (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100211/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (100211/32000:ℚ) (10041/3200:ℚ) (10041/6841:ℚ) supportGrid310SharedP10041D3200N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP10041D3200N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 false false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S6CompactSplitPartTaGrouped4Support16

#print axioms solution
