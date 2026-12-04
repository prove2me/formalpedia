-- Prove2me | solution 1 for Hlawka310.collision_cases_Split205S5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:07:25.745245+00:00
-- url     : https://prove2.me/submissions/ef927df3-6107-48a6-b6ec-f47a6858bc72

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

private def supportWords : Array ℕ := #[685176241961174598917667252933982575915267244279883293518160501177157961484432533231367175627073263365688368152826159942401066204424778290147952567175303927428269793283564444789588892902498812714936412445020014971492349231095372254021192360577412186429470179986207076704696255504307510920918230465194064367467206704803270028743388303496999143158436733470917983065614206256793292373151553984312875180085271314116361,
  642367956548382465775229821358006705015584648919877378831417677213612145566951643143663039191733247143819195059712966743701790321118324697909152108246587746389939885611676086989711289217331539060250515100463933259743081296797238335167734751396771666745872101996807233435670325661069947234805601952903745329931395750326651055875444508308490658262787787911421110230414522953857548020119180708451583039432390603865962,
  624404036425506992992295432925636174276012783210966544980623516576495284246893464219088629796629796800535951015804130816860265980797153769151486334658097932585228711782710361699856139406368425037422832497160605756532288442751934172204118699612971101845031868902999121188559807461763832611900944843425060607208533824393836898572802033651078447156249610940233565841628220085476191537927311594850049579811414325513923,
  115909869837831231698200364980922264388489004473441303489122402305699597051578399339719039006766346308427334777487884523573586866843712722709001428445085422183897920147848734956175807759435443635201636636102856258903416796137216893795361698372146615314844617024452622814558919846916989229625662909758651714991389156667826146195860093583143114393593109085170870304065109544708257174714872096677460184237486085287976,
  734543690616628131607807046330808718463328831448711854850213284313389910748088001854358355986637594572185237816548517129909052060546425890567478919742102561623770986269809826455142084045141987272925815050100672775319122546394838684941142192820434303227949067254137369271727465518801641831027310973991968239602771436858438925914884213059691068640583764155410730352395687850945524281317659006311310445299661379602271,
  704643111065928091882536535196385735007750705221230813022554038140952171585113402671458083942318158139876457159161411246262305128203225256173083391567565997970935776809187104381508662401294545282417524562767716480389412539490641098397941258584544564959336350892709599161654760246088303942597202439665648200372560061929606149357526697112425873495319695723001735175520035772060007233771704010941708678298569936379355,
  495062126096976298318254009923078552184093304537546589264332975362703747617796737500440315469640695948912797889063236280567907626571653784228495740456647767733199660464582276238527555727499536376160348880319604204338145911405922651238363252702602883800654769107431811291178713768557962145743918195094787639272633823384819621051923344805398993849211696987972160080383815398490946329087423182051954736687221631061111,
  722042679509552389578676032541438393474545127620603649583203370464599919959380520512135507865460666813606736293392279863886609254135242080603874295728348625579987766395925628321116088646434778881651019602348971899654188457899467629354718833101176000899891924109798942281704296419778174876298095413177399536017452978796918954441467212353317588026162219196864723648925883461008823833737553915764092571733506980898864,
  313596466450347416318529853040898141650927917339329129654647575865186983262029361521763273964566802365942736328969810797827909524198065955217064755510254332633926113561733916066668880173364520060475904941056254150929008837126203409794764613274278009653549900844398556015874213571613221393814663336527974386918203083354753896481914181896507182205597525179212473289064967257192930764601649131774172467596977482744328,
  644692183373000430961938477012041901156268552144339235796381614527072286743591987835174651057963778208336671398143212817760191073644728872743005492750604178905506408209417825764710973884369351980106553753924390238573623547659595290687839143003673425763643744687288792244001930823196104765045460670365691352261282605374914248116122673459012386714927396516510799625292013944741051007970892084799837195698205260264622,
  734861040957968273845099151577565615751893885554880573086063030829502314844315669659573164721010910618871119797919320887486227358653905487957402734818811171094622185173313970208105272297882617178722865427717411365673734119141924887974078086918323275167805706341258285824110780236507550728555235100870449376601176059680931034526472753134897342023967862215016904832934747194761869687651042429139559509579240963786470,
  857241913440854998129018787253781399947978799998377108395049927995119489128567303512320717436572501820334379205435252798514135370969106999288526104568680939193041764814361870812146514836415905609947795085635074869381805604378801140023589975877143745346204534526680166210384901685760966696786143461087277276152665930167243312089890613508659420841501505852707086006938497280887386385385947419052982961304247000538349,
  914982422206391027140237317979986351549399997328940165057392899505325430927773363569884925425645223621611691459413713440201464541908279721564930590157623946427936216271558531446058729888600286110506054688897219717529571174753495315376968639469013569666217079074192319148437891071629598203894176899519373508888360562528232077161040796456284411009785296794948718811594257887043371207666466071915788732122126456549973,
  657514607744545575456151481856312917591869024566715017292486725291931765301716529241887217209576612234529212328101903545947805686442530981583409878498851122126565209971335088718374769885505934854991482448600127971436363463976261032645344200546662703354372627282111457032797484579403136520742394068269222306982450029995667907277073481174530878120997734918948517264182855600443209823068888505802136748628902410203274,
  382535657498878653905913616441830793464599791929137229501095622098025208717671078483226029791362279456221958443296408846586743283591682634363649311938052869745057631452727667573083883196394596840218151593208337787322212737976797197613618835687975416444661150329922384515146085747006408321522833669047342555809928136820095454715648318874294306998669189394843291416618053298554955881433387847157018719223667646007715,
  700536592255760556154428132525817711097950393504682961821430543110611970984192591171710509590408340604168965856271609322043095229092113092607219121961433260112980865264043926696931136842294945317151964622060616856181897454567593322477849935227187902725218686896998263780620782020313607957592806338231698913504886891205863233303084252426815959055697758210366568012145750975184732792167656434198149322557101729666806,
  851342320188870617760635024154435741933389716887531386311176558505030577442944687051450320926552686583922727277098405803333338610740676039033572212371036782146109173146571663277234041800233627121616042873147586041755859922077228072914198751207804108800144390771216122021692520570621078765964951781948191368886670295091093836881053353258725340613414791203996519969204831274545220356569238876241230198722726204353004,
  674796737414780314863524160412976734100803447182708725182238965860213743471225701865732408080409695470608030717554738293889416535305277666305284806187497978186513216888325603293035314016663377137376322079534483551731822673233747764347595929195113645088711629199767482046762534332209751543382916255852603711632740960202567267518820779975447663821823772756175557375892738116077380418500953368306125366456751077364603,
  460383022182753346160136912939763648987326928450420136050656306515767248889445176436638928582096213925795616091731633926783661902782601236548354351159828264814028566203681315328823293870829525197248253336443273803410249643116371357947721292442308915237086669212424077455183576597195208123895287144006670798083364474156781214784644609771083072275566651326890986352743678954317215785231228278270022375703013768110842,
  886384231065985064514899332817799199174781871259500239985016965026554663968754807670090061987399562104597684732057199233759423000032351711335770528085546569617514242746194535590683889797491543854694583829632820329823150723811526100475657737580697734676473578294700477828625311456310750060311290836486964617035450218708689915597254700096217090666310842857419819641105661326933975075936461315468289184987920393603394,
  887551698910909433331180370605078838806178589703490799199815999816807577625234871200554271715270507707985727640735672361884639361761851486501883448046490030545090605819677365422714256036490612868551443583719358665144790537856476951533823393039559920316287995193147763158170525149421019427853878002626765623307352227925118573091598780218714162159092251754685655684511556544894069560130299044744082871895669148463509,
  666498423785806404501364775914013571128879187523496881475481032388816765629282724879190060500540036580219741791668329311378387850984886233486087305472868480407908271587337258338589207691990819653866424675862039798638895733842782269174805941008223921160817568444948040293548957954514475646041712855595642383292805992898283058418856653631615405763586259115745580824474806182551329788672767102583108165770140344873304,
  883703217621590920306746095897627510549314528864157015252751993721927961579564773891683661147398024225542542214743383211531797224444496292361766104967285948365040157279441723396646651947193591609925628956493955519279152693022018515773414847601772453330479214650109662713204554938591667658647948700785387534644712043001631380148402231267652151916748446216168284099042600142299636526715026867466875252183450925530722,
  913536586875311239063367048034283537320816347099620725005443269087678211003932501655967883699900208571103929645598700363966905299630698521145364953607035125988790935243847740285162867530072199114636191451192066499163528245755175553273595618811800621951454773294596628836092176725800428646323336005604040152808567495661532951156564792996368168918801714299463030347904459278363792828264169423735947006208248597951324,
  379260536481831412347039938090768065497705994060535862762528617871884618165836932807236587774117666935761006466766331966948261412010163009620051062265106445185533604888807135877902680473468676237560329357008413880462709249755851966850503103261986016517201275700382681624851979320339816288332400464245321937269985639694446500828578630112368279283988095696434459612054358067908513066803165397840557434762248684864973,
  610494592585752089094579930601660222315884416870917396686542937820664511793404669978898657331679640584616250717206313319381458480907959119803585815160909922165064001662386197917759049952945528889784298151084028095853966063295054064514387926559357058310817131904225987986767515042864171352594190007217499772334137487136759879119596768825604869545734780935945125914084037621140380838234634150175595571599915691793950,
  935506150636927574898783300537923892417516292997612714799981803889073399094188272424477336344737220285887170316773940863561256040761603702868750659176882521187667330501795835461759826751816900237288190037733175561995980094923745758846163847426098593920957437069077476590738211290114238358946855667011578269347802562532066043215965427876634566453016188100928542685780137046509844700065149554902492010950050426705917,
  861133511803502959796480084286848582142750131507186345777499292560146470592167822126001082171804270174361207561114743646170358478964314716235306591473956639044789728820406973738927569467229224906957203442868970223467245179113762729634529978402431118778980228919943442426440536920756041759806527299907187847001894940677595970735429243622910245759330910252415203725425607471956519149716254489062299403660287300193840,
  750842248028341611202233957555149119433134463528413004786293640404672384439843348901249926666785690400294292332940117830350655416240814064104795100421551657253027578549004755481920040283444138254112299515785317012358356183898853924939766872905207629032502576371996101670186971151532697599134039799470292816118265482323855801527470755058530879445400749734811954840883588975849034710714690554020835120665831920478994,
  763067197550762785455427267290587036971888428442660325060028434371510981714408995837636776971793373413439133098526191455272652463644326300733564785020931354115886677716152808588370464419019558887607602163369650912259530342882520538791957413989734368583492813698573429233412485885200248935099722717622781219868970990412701359368341066839339982184867171349949256681775916254927376486815042874994556292194159456395802,
  33753696237970761127806771]

private def model : ClippedChartReplay 128 481 39 4 where
  core := ⟨⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20489070067/1250000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(138070285533/625000000000:ℚ),(40623759311/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4866478813287/5000000000000:ℚ),(308020513561/2500000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10674506800889/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1236139472201/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(325508147193/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1778516434147/2000000000000:ℚ),(150227235463/500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(69913068881/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7399221475419/10000000000000:ℚ),(634132183623/1250000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433477855281/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(221628401047/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(143122679497/200000000000:ℚ),(2019400544561/5000000000000:ℚ),(749486140739/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1236139472201/5000000000000:ℚ),(68824027301/400000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(68824027301/400000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(69799730739/1000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(-111946338559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8225718362989/10000000000000:ℚ),(2123280290707/5000000000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9488696998003/10000000000000:ℚ),(305494576563/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7988893299151/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(547188409733/625000000000:ℚ),(99624006123/312500000000:ℚ),(38097822313/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7167125977511/10000000000000:ℚ),(1326288241723/2500000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4385847946591/5000000000000:ℚ),(395715801583/1250000000000:ℚ),(6507475299/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1438966789831/2000000000000:ℚ),(329840312203/625000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8250693240447/10000000000000:ℚ),(1055396425989/2500000000000:ℚ),(800324487/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8516822944797/10000000000000:ℚ),(395715801583/1250000000000:ℚ),(3592629061/31250000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(697332943371/1000000000000:ℚ),(329840312203/625000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8678004648201/10000000000000:ℚ),(150227235463/500000000000:ℚ),(247114899029/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361440692077/500000000000:ℚ),(634132183623/1250000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4131535110701/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(196018017463/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3793269346999/5000000000000:ℚ),(2019400544561/5000000000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1439238575523/2500000000000:ℚ),(71518301931/156250000000:ℚ),(964688500313/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(150227235463/500000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576084810359/2500000000000:ℚ),(634132183623/1250000000000:ℚ),(131651063503/500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(440510528721/625000000000:ℚ),(71518301931/156250000000:ℚ),(106856756233/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2019400544561/5000000000000:ℚ),(-1344893743673/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7855723811229/10000000000000:ℚ),(71518301931/156250000000:ℚ),(132549331967/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(32283215553/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32283215553/2500000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1013782342293/2500000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩],![⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(113636641191/1000000000000:ℚ),(113636641191/1000000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(1013782342293/2500000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1013782342293/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 481 39 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 734374242720634280429239594052800736761259852032395291059868361629505069874930684880726098527959598924343099379711832296546496388082522472065568102977524697934753152649322191976647896683667446015890014273670034175922784561497036526817936299467008 (-3720789845015092717989171/972625000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 966274552855055697059579117176397404656510197017932657284288210564154550372938625131929203868404809150610422599255297503085693677447437123662554145473099543393356222645837502195596622365460535876394754500578328148490466502854707594129197503541506 (-3702394290226204763280051/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 835069856144475596243350788997164150551153673683590151804950957605195584450490618902356151888970012531511346521842079626693511834687175507621383388280797708896411884135559850125238831123633501413014456959481555135135306625781990635223777682231554 (-2984892057139585831781559/778100000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 306865202645339379671984243842027109463330159748705549693427004224280158066918342275864433339955637784442831747165587195035716585259473544971754308546276413371162539249356285955465204432172067866787330145142277370497566053412853432250972609237248 (-74429023506424010927979/19452500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 461002737759544579673548928835915866199894515743626500338137055494220307547264348573744860272672579061496006333433192294227482702235977992756783685365696751406598758174001418742826196998702393322607217041264590520700547502155631524160251640639747 (-3690336426992249558818383/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 342074689121700078198809899572529130736962903135346369798227654151816423167955626065515622128195874856944216328512185004520192570631469212218295180521567689067809660932326804696906012300620065372313685093337459759455694721369639012916214536130819 (-1491844731817971665691393/389050000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 358103293471774352655002112644599856186738042568370803738210942099754251628198132828352657842120846160333049193417653619581954569306988686447991565395579755813896558390868331515938543978842584956666987322543309596361913646619167027189243933810945 (-14906112612424017233918967/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 18455658134497662377718185903988570580706153403185046597982498153888979524001663996385380332312822701065291096624313301087059114783135508085216537850701863963896722355105636003020945029484654083321833359331463618365787812756610819760739895939202 (-14899316708321191041954153/3890500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 799634803242376881222624706310600357295500556566668766263230066245399483324482613284686402642881989847625992337036947881514633275983600226933484346968040308423519728157133570412105855445093887878592025030249456585624817782972455788261584214638857 (-7426724661755080679260023/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 464181010373272787970859184998659854462078276813196104789000911080446634148116568250154023849935625152866821405796268456170270616933058145789208715466687161585870654909307479580216640608171891168319832574597534986882413503684444763986185942335753 (-2986515840123721876911171/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 724443016630801711151197159693687159260125453881014173126235510763122218459273799978194912989609919157297476737079838421297199535033888043154382378567503191234503434705240338948843356885106817067164531363183720203123819673645654058985477781082379 (-3731701796484994419182523/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1189419030725026997326303491818915301056364464777326658564852919390064887179691968939330202453308140887087143591107443906158220821151351988312834471699772183757084666454354565397181706094518100662951226120609140740409917923162404739530358833152130 (-14901674048139012746730003/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2062408972588111600668581292128904475209614173554222441898703405956297759334860646225340420934258695243863994796790530348398827661600885234675616920821154620661479224235859901379917371406636587951728537493330591175778016916265716338659895834980621 (-14876073474393718599499269/3890500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1146324799510305237464114557268992271025968486313472162379439664161650137613354333911658067441105993031475170549749191733231374521088880721780755297901923169859794949313272035897010042204735891565027197033302683304952217742853622654321076166725897 (-14708787347148461913517161/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 676772834464584268138050561324304876218732469276993504909330612848964507942522800048136927324231534831041546870764164578793680924814276793331511718042738438345658779026812610167869966712866653091883185043143424205127897823839713195870304266301705 (-7465603664857151322086157/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 997593930130047087312572199942702824315072641813572450766247026547353387243659655221917407410681925995859925619598923421229118229448278442905841500207824797362965613214247794946231906255830252101714168600822718574561982685163606509716054762828043 (-7456461691158508179812841/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 841815229963549373374413413954089071233641872176110995914911157535045476878650949160010738511796008938057857028638957837092796114466453058858882592700611216598676617016487732574450088642364214474320341128518320934094146776768058918867783203897604 (-931505455161964635973467/243156250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1224784147616374219612051606803176223749219697754758370520705839268051307133646815472958790971924421430637530818502455848260184536335596417910954617677977936579583381310430338273555408890284353395286631717830841526999862022826173851462272177143938 (-2989825662065275074371571/778100000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1231689788204219443297821250616310741818100887599403931966224468629417403015467941490653983805745992623746258797591632008426513634853716553119965156540530796675534305197504143402495835668703769272998909033655243339969577633257021665656808594501762 (-14752506391963037766513/3875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3021638923757837666642375347469614618028428034675400590020514172985725151089337988921544502184004461477997564712454344459066366273794224684659221871775825134732191248616856771312794253232709913441134770742998452633763041025220968722803496855978254 (-3733626633671478737303409/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2017205669245814915310851793189918146482912433207621984011654297509303535733128627434918556864486835883692733488888079729565527930290109861174469188929497908658755915456693745292018667178879839568768556323249005905468377913184771835405788152877186 (-1475073923651548342307043/389050000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 2 true
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3298740036729143310764781612915421101158413752451277669336217284004263367311273170810577635565801512582910021896876305431543924030037361137836761065752773599048426884661218609515600228025601888534946214317318464440390534431383135108764942715269393 (-1847686255300210917463563/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2591212158523392732682700236579468020275160093697294573091807007331761531292964823205687545911742846362670224965907898803555232688597336943665429592644102768967213271976852938238231508776586443440215339134628250848314742471788565381122668699779348 (-7472816987320568286528633/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2962583080900547229878289980370137812997853829723303945687330140182423248141459460539445748590538570476290970977407974968106502821893460090889915777196227346108653449112101718394716344181498518431527450310589455378001738918210944830286655790194945 (-373617331915571616260547/97262500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3293410391771281826718730181580889108662504776235274443232897336173458231075229102845860727064420336461162145838087443115141293284049778092025042410711507774481479850280250986462379166880970436613476356822798072803745993769960773375985667128344849 (-295152165239613864069747/77810000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2878681512999198921308444575717076437680737266115404132416952922702229560959190990070090499258806452963273776681645549220429327566964938206752455052480391902828276320770599048671124772103348531114443500916794312326637011531096000950505365894177044 (-742427397045711990150669/194525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2496030758613161363786508378606821149366887455897192462243804915736741584107397298996000533208903731638203182178215985495695017820377247465049504269181501323865289059889858201281883498004648747475535556098800455891726019296220846448122924688392321 (-1481520371005064165006967/389050000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2075747632193940762420196064349799575726207715276612828045695967695229767236982117877109948021814670058761026869630705383168606017173227790887270365963408520830003871697939047277857868365636486099380742492705790734507964648484627847281454528745728 (-7346588816141962201614459/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1564640132357747471385290057122619114901604046348524184112624674010198234897497189634782375242903449669013199139325746396243596648266470674276806381404159836047600202697642438153749646990480862291977949160965874626780060429545038097449397921775875 (-14932416238067993507423121/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3279771176624276623056963316439868008432168071276201295806743066599730633710785476656090916913489604143330316161687303305020896523383045666077691521253400578155883367815218177994927669009375713155465830328465363842753488851547506380306113465925889 (-1485560771269836285839523/389050000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2332631038888509326288249304567917305245946355699409589840174172017991051866183990539195745412911399453709750886375248805797622128134462721175327230227257684980604520810540559384670185613713110940169720259851465974063723670270624410057617462550657 (-1847788390165211322407217/486312500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1504546996505242046713596630226043692783041437122848052932030130421650696215873380574063755592693991018139873944955898363853083217770858110679728329886925366014114252539103199406417578389102803345143468320471083899144617120907190898707034279133443 (-7436755094970589526936859/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2806005234832426746812838905497002153858843779768074400218455749275178072281990179077068630559741499396947297611575965110933093806077716539752516262321799606526353635354309726011360083312794031364449444272637238719634904298217015344198257645142274 (-7415249807561793950166603/1945250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2256758359443769934250246182016919336902213701710097647698726745401441640605706550097147967700209313917254423397660735723589658050496213509921698678208042402086139911703265689518089679037712535601051979344935677882615881482729338412849826139996417 (-3735707563483170175954983/972625000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2209327444389194779498834307915581647617227927265941981216958188525993115655667810859606866495070135815094099273084724832513193014019449917902387183168017632798473393810118357704076368207382223527266704421546227802299156039300455226503585949753601 (-1868186083424889065430927/486312500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1807125238184149530069062640280673775917419143857160088830693318707164354686698587919916269336947539114457113785404636191915514787490770897553826019305962609223802960551071905165172032208269531706788729414528858891473906742678740030550047940202627 (-594719409233251939689393/155620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303336691642915520946303024043071953991001374449342070065845649685349346387625976872145986474051658973324274999044429219589805463014954468960107385243421392433568843426172933398636876888229782468476304460712506046297101611619649255834091599859841 (-3713572112534143532452419/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3104640492039266925443633825568909726821269265242775664439931570257445063884887053745796279296252888939827705655014176253585790217760810651659584443674655203470326845484776387794061941197427138762119374788710770386882852344516076729999383882891395 (-7438550685737329804040151/1945250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1826591125833579700397851106892190801117304708630024837681352926543438848519732253505623986132821451997865124268507480401108281233726287540184088239083884160602072960601444650760470766443252276485453465848656637831935706844893921642174854086586651 (-7462534839284353699022397/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1298048122695837230118862151778580793471708107955324385393307166228630432497039903974259014178763575990061607420194295389037571256401366287586575922756843211969814879449091597870715272720780896447305166749145958486988873248337698358926077126459522 (-14826215216330202382224387/3890500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1377012130097363562936484254553125691841220526580852842943401203297542005893976924094251494843399822205688343370499956746474450993242505429661055285146555342935844029964596915007130207815129699363722324827708270080774654961980560541395093253878043 (-14831645739522685040252133/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318346760136535953359168144749355529605196586969358283339550355841596101274519193408297082935529399740516446627061288459032450201315855494790460302944727717368542715851751557022600680121239845527239073481221249271986456137347886452590772050780445 (-3717336741681480594267663/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1180753320843146197303462923076768353760611231967657762249373501843925785578367966868222896896535996957319712210798878625841232256645699400385905722639837329862498833836293186892422793677157643608896839446678054117552803717261273377443018250322204 (-3735430937556303962375667/972625000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2098921534947472776544383929757029967272014953252058547162329094633767343540232490727588440657665275276402553309034396754970082785745337900187869435211677889966775972033967452538597019158147940199822384084603789415151520017376400733945340064952585 (-14943957405147791301880431/3890500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1587211804010879404470971390111282632167563503019019168128389177498767132710733892738484176660489870539145135697942415638094772953565434723757216678324073960687325862684699759582874620133247796398751989853339187123944872015099611675626742022824202 (-7435043429876791887822231/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3026397151135119108771897703129325316371697790431002533674943128597635838949534798518489485382231920239766462154182025485188860915151979180971273126766903115928680362683390473601757830083103288848088102309806374255830915167134042300984083464482947 (-592916244761657089129953/155620000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1334465457474079621753291167182646429316924989361904430738792927461892329847247083817893408922041242694859055031508525534959106962852813740824462168969488845973141895769592486602742648259284057757272340049816515086106101753863147057975805012517131 (-597453657292384642177809/155620000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2472348107195944606467760126961837815134955581920161552652487974868296109923547653199067427465117528695561478114345590459580941462137102899944335737166869127646813652264816575570120576555018076927290923875821829832985332527159997763472461449138307 (-7428587430200301005848887/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2355489044458283755715451721623004002393829759729222214416551576179652848695018180069178726204475072428737891007870548418543289240291503754100242816754570459882414554006666614435462924435978575614724062433190626809955128327259426323837293953478784 (-1494286420983239854729011/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1588589295976828220554412941880296869568043063882803428195176656301059106509138425264772288973350620134065261968672693511153474285066083864074718697543092030754077484545967125584779854185834500884650920151752895375896927110833994330172875173458049 (-59373763447167498720237/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2430670099734131240795845252664697654342927632096332565679042048388857751457907606379746111520853321067555178121868110139591023517755751976102113235088580440998101485993610915738784329752973225429587218124890755247955854265143948122876751686607135 (-7384154692077529421050629/1945250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2537921230894228608397641948247650046928128683751248859053295995437790066879651697542786020145382767442393648354248540258196138149251435289741349874914887440608485317887487519926365997761693208365418292980145630832381856046278397160337590675468419 (-7371563418439989024259173/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895745728643329399316912661284322186735825053767374490766558986648200044087317406927364509052285020804509714976553763358685879039498979130331873091077123917132004020859423881556710874718506183898223168941031649045423753034987986197594991467204737 (-2975056076477470186682139/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2399752834985760180036825501537237631081751910735029556780535150723377989869248457161241712272052357403626469982282661476465975919715487230014507233269163301394325049179553949339405800497354326751039016298173748410034324129999674144753628744777857 (-1842644453125189868364423/486312500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1748495757546592816158870443683008497812955614928059626049119320997119148435045383302406944993424015761519462285903052973476745837852547687224850737571276109669439476352900956063731537281598348372434804078784344745730723550620375541018549068906627 (-3718494845781436877710161/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1445908712004878887717358912689303399800796682769520527732866398369905998359081401875210712176101484882874647232350463293921438596618759986742086153551766178057546403378857663279137752718401550384186295338031960899919839075337752329071122794533150 (-371959120921089051321387/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1789216696561836524719691780327860785255149504416845740352453545431596277064295963517671407210826907451830490572906532790103737730050811727863789674085221935045296768116229408269884289345042556738401132722087008893055848446379613453978829934711071 (-1851265587586184972771817/486312500000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2346102251328122853322598671098744765629411821907989844996392383717049468382549471266232229056256765056630232064336255304077122089178773947289020731681237005894681489550166914145212895456682213539766766698996182922525201147568812342485227475763465 (-463946596169451672660189/121578125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2990939072745682353175620717843476208058418663621073025523320513844070985523999897358330728457457850679240232125086860505330249049228966831905120855946124654179390542194428390544830327624931207261558073271046245293574870805111559005374090330484867 (-14814500738641787450589723/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902725889501848745670852203433910282998624296891535690945604789565239344760266079899252865720276108830394550079843178575727366731839105265086233037095664587164820686840912738850412470644261019311572700449651311296566321104034759432997767309771019 (-1488793894110868722260709/389050000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1914192425914851955875060928236634636407392314034085965611542405678150292922673436267696869090955322828419392810902586689820654850517470694177990904206208234981233781091954437710885437864145297367487568686996555961512014534500113623056865483518217 (-240881681008869892246599/62750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1210101518445280908171482308271625819024139547789815921763058841834759980248397372255348275853797912191446806754111159081222903743369465730077473570951267217438000798399144083038519208327317634111157751355520014206251856667119796501287629510193417 (-14890112942322588981526239/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1432268481027550736280929154670348526312260864130714343680794365939438969913875300196578242182958153203706226695182904341820986488944686290510610048576991063836174904156076442189582583179011566786053994080564448610249353903698922114768136701710601 (-14806929817238580330721701/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2011969428583876204860143397183635049854834750546688560256368170140645296439848127715081885862274567089283464672628651506686778623641789776781884297677517843339350803448716912859465461077753855325973664287554320479983750020044823902279513478930697 (-14895543379499823115626591/3890500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 993598617372839973663005742248540427615321614235975564876645314777224131697456055494482487701284708284065803364848022573094508095214954009706094467725505223615238005543163647534146777597638144358000725437166013102360359452648382577169166665466123 (-14898237015581699147893323/3890500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 910570403080610694889072979201359444626488021884831799207720179834287521279283423144862635546599808665392572060904376176624098091246059663436324299035104100285169237158462127427191406971615683762451388415748278949421478408269674292173654726746381 (-1493499321758642847703443/389050000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2178800414766735610224584459680174823662356612996140572967219694972154859879616267560491267880998885912812331802735838255478777861200212462131730247839777041869148037023998030039474612372099984676156609071201053786063896169790744934181889857044762 (-3733745688681040986071823/972625000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2080906305094234139843615821807267315022179391436822810759342316507588644285512724643932686195400356474595658010836836926241261594293174633494295069064895950405135150670615756755736910722061880704502274214446651258308637063585062414923473079132291 (-461583945329943369509043/121578125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 856168808250538725668316817997574024100948336448622324354878504031070536349529931562870273966897890345580698264656588799689644948920955055174424261466763706971855326424965176788468996942332444312648621881837469898414311039558808081481260651765889 (-3713849256590695472451117/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2141360894213477919099878358513102708436111277480333178850290513404358887800627806362889194850469060779328895749245078477333510611591417419335376433284055464375461329448937653914882750215920636607965733929448652862641315236972250661131640251064607 (-1837561318420883737507029/486312500000000000000000:ℚ) true))))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1039702467320615228067111326091274807981284865396613463200310572488522283988381236127931808907438452521630549454774977916327709889501785109354886522130299870378373770885634409544238176735927432698034676353648575207268138112732727678550594779631746 (-115653693407712504968751/30394531250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672090563287371199232781963914739441009498024924617519432003536630442268621392774227316082490740491805703439711600386952365081648900290338359721112091609613796575114824074065059128815535891585156379164369220029433643971196204714518365177599639682 (-2958715373663960207543961/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1456702846884348823102823283978780191356540511416934754032064005256883710951079109391168673238193496849533156686773496306508325817421866848375036637824185278834243535534787293600037510164215263984785842399024920782367446293599114905943997239193730 (-7410154567242059295546813/1945250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1321007086171634917696808566413109384327336005482372377048647601886386470805690245519473822136600146938536169563139714406757021011899384550424061124899669468687611990508451876023555819553715178573853980017721923501180726821375223626340980132782370 (-372554030638540770796659/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 940499759815660354617706313127247967468156499772820038749649872627631686186538920654694514901678883178848175668047851120861851173535472837113743361521958357887248054494773286858014075841708320663617154562027058207161277144143021507424674665861411 (-1842638170958212802993061/486312500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 553578532889334430595221731952213243417335961005602526324344362061289364073387292633768324147362547551073363867851346752340289852930104380609737942849528789056977913661906232901944178298301309738056579403068156429473697078473276679626375932223778 (-2967396957115729285333467/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574868423699952210376741531804415342884351761390307067732239908526261778688191619992994150195446694322004309325242816668556085617947282705991029324262138037024393775520536391239591391956469409000933866385461417636513870312412114021806126394597666 (-14830404588447681231510633/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 674497166163912989251052737048939496667589757617700797901429587329915184760562915339978065809302883771730430763477545448568921321444633327217642422810472491172448918332509217014010933071571808640082568682789307690256281108089045864750564796739875 (-14941159743851859938628243/3890500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 597557005330491295165674700804130198715248295900464818383743630830454161847432004814908165158768073772306019135745250766581926479984332910863588568623751696083745579216759871239740300025026477779112011695455392034158042709302812355448729755013250 (-933067503779275573899111/243156250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2112548221520484594650021075809365455464538966086015429376194619299231009413018520469998927908916714546140203018346826380043620935641510657433204664450585226055389514718397564946991322327912768679402071038374063453420086160858480062122923900203297 (-14907712350158261887132179/3890500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1284569851537820431578904560426010490614886954005267969214047875951002119736874289509065155720154504284759352688436222648066124278287849694645897717621847747588941004900845389388740508154514993648043817221556998970932428187367911837416329705459842 (-933674326251146749124313/243156250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 785489365984032608407163558387087283689122860999185351085370575825230418191547825123377621164150885757818178092260203094253736915684612596614350858858199567144624553874403790673449478779482141396397209875489677619560810417551953311851546346274946 (-7447492570238827755661281/1945250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1123920818001387780194164612878618302480586081231275600852331397347573117595254841894728780723148676561536803537834655532526234188969876707368236794700956718513578527033100610959001427938857434515611165810495870479726182299107912677952219148194062 (-1491119489865040567754547/389050000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 858301348663285627810788332125886611110900087718311418023229871095671200103263135202649913195896700115874041080410136984694638700791108997367407340947972810317355708647496191195774871783123737626511659720393011527009590095816414517495720945934626 (-7473344148581474145258609/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1388279147016008899773239363966403710896571263832980864335270422221596377983135008525645500109602008832710626539476788275739175334255746973114492354805688961723800006445780261104927503055835367446080975284931574995868765265782717631085942847996195 (-1859345145957373999733673/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2814673861970621812895509772662916599059701049756547717643703584042697141225745295747257494824536376145834531010258056566220786088672457054198332047082744477698530384008003094380399736557233741925011588285805761624651602661823534371396582025674882 (-1481679100960664916703893/389050000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1019682274924520339221674322112404467980523158921890858205691316045186253124540839454696267107888853924768079961190430958111376098104660021591898735456167287675195378965840333809372176748715480599912026280284393112451871540759582448701712173719682 (-2989827879989261435231943/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2307785808736147247108504245407406815233191296769830174151480937778274115402122906846818775353238832730115204317469598507123064763469019543617332456127023237652853915246230515504434564500545150132069594225251755026482221691719005891928297059582082 (-7239441390213053897990097/1945250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1361009260115491664489691743513130224306613466881354252910588022934350437166726227051640891556231453173730490557247231354045159878598928615185520722768304580789181373758664360769659705593005819680121567112366227370525474973136542751035412733259906 (-14881214352518764431150849/3890500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1946380129741206566601067233206950411441289381545959001692961248160270843511677489984881036541391843656083453250768888283558656086126065479889410344962481278841141460586579734638109451415837730129910732320544264274916488091314416892161147453514018 (-2966383210133237414301729/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 969193241750666701642276155280528648848283829686239029300086370449481838438575522058616389418453873849060967387462453363853205737460543322380028017953512935426549957930535474255017355445477310437724338277656162329841810926822446896175751945773347 (-1490878313531281395387981/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340360622056648224779970119017470754763633629183017692481402569531517756154436088659941948338769654410834945877814059600009798934084097511957548093022778395831141613113801943095064035511715606171315007218571545520297081432158506746246561141825824 (-1468570315845078431671857/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 949755250364743521993284282940953267649480138870668539105725568091036536358780115907854883731693344637509707497636375416788103812292772126942444770979758925510471346602213356921968170875510715818640261530641349348439368827495293447882053703164193 (-232971405202016801822073/60789062500000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 719980343783871279628315955398505588570409645925734478168612762256972085242008307800149324303518185950349507338564348376419182990396860745082763070951443647690825986769061461248499526556609426915475970971065648574727044347381667206640712828277026 (-14903414847366693891261711/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 842792302453417047854905890832646966463248467608418642009684782378665881878887537877219030404297799791953994017393575484920041426516669631294290718498080510095921466620885607307809433394953113138823116249809618877413898895875544741747495497072931 (-14937980160349094911589217/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429754066553864256776528829648197803020747199675945849511681374347057021519456555629573589434854769726512537879029006814283948100842594542399820547250784769775878904091027487982036979553902129554603261897213506257924362586928725949619195661648161 (-7407492499936011412164117/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 632484143070709993694294766653678752736017849666991282939466292993627566117542498119013575176302066000199203023188091865263792165559181031700066837467336840551936865118219375563361904024237865090387907424273823603700069948361342705191558498427150 (-371466204411415995310899/97262500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 603790322525596654210211209012749565244911827936413857658252502511597390878838668141682309709406729447787395712634276584564523462560193216276692785292942374837497726836233260056592822166386986184419631841441044238367978330684371035579114347041032 (-746644777273243324898553/194525000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (251/80:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤481) (j : Fin n) :
    Fin 481 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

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

private theorem supportThrough481 : ∀ j : Fin 1,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  have packed : ∀ j : Fin 1,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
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
  by_cases h481 : j.val<481
  · let offset : Fin 1 := ⟨j.val-480,by omega⟩
    have atIndex : supportIndex 480 (by decide) offset=j := by
      apply Fin.ext
      change 480+(j.val-480)=j.val
      omega
    have valid := supportThrough481 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 734374242720634280429239594052800736761259852032395291059868361629505069874930684880726098527959598924343099379711832296546496388082522472065568102977524697934753152649322191976647896683667446015890014273670034175922784561497036526817936299467008 (-3720789845015092717989171/972625000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 966274552855055697059579117176397404656510197017932657284288210564154550372938625131929203868404809150610422599255297503085693677447437123662554145473099543393356222645837502195596622365460535876394754500578328148490466502854707594129197503541506 (-3702394290226204763280051/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 835069856144475596243350788997164150551153673683590151804950957605195584450490618902356151888970012531511346521842079626693511834687175507621383388280797708896411884135559850125238831123633501413014456959481555135135306625781990635223777682231554 (-2984892057139585831781559/778100000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 306865202645339379671984243842027109463330159748705549693427004224280158066918342275864433339955637784442831747165587195035716585259473544971754308546276413371162539249356285955465204432172067866787330145142277370497566053412853432250972609237248 (-74429023506424010927979/19452500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 461002737759544579673548928835915866199894515743626500338137055494220307547264348573744860272672579061496006333433192294227482702235977992756783685365696751406598758174001418742826196998702393322607217041264590520700547502155631524160251640639747 (-3690336426992249558818383/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 342074689121700078198809899572529130736962903135346369798227654151816423167955626065515622128195874856944216328512185004520192570631469212218295180521567689067809660932326804696906012300620065372313685093337459759455694721369639012916214536130819 (-1491844731817971665691393/389050000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 358103293471774352655002112644599856186738042568370803738210942099754251628198132828352657842120846160333049193417653619581954569306988686447991565395579755813896558390868331515938543978842584956666987322543309596361913646619167027189243933810945 (-14906112612424017233918967/3890500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 18455658134497662377718185903988570580706153403185046597982498153888979524001663996385380332312822701065291096624313301087059114783135508085216537850701863963896722355105636003020945029484654083321833359331463618365787812756610819760739895939202 (-14899316708321191041954153/3890500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 481 39 4 :=
  .split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 799634803242376881222624706310600357295500556566668766263230066245399483324482613284686402642881989847625992337036947881514633275983600226933484346968040308423519728157133570412105855445093887878592025030249456585624817782972455788261584214638857 (-7426724661755080679260023/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 464181010373272787970859184998659854462078276813196104789000911080446634148116568250154023849935625152866821405796268456170270616933058145789208715466687161585870654909307479580216640608171891168319832574597534986882413503684444763986185942335753 (-2986515840123721876911171/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 724443016630801711151197159693687159260125453881014173126235510763122218459273799978194912989609919157297476737079838421297199535033888043154382378567503191234503434705240338948843356885106817067164531363183720203123819673645654058985477781082379 (-3731701796484994419182523/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1189419030725026997326303491818915301056364464777326658564852919390064887179691968939330202453308140887087143591107443906158220821151351988312834471699772183757084666454354565397181706094518100662951226120609140740409917923162404739530358833152130 (-14901674048139012746730003/3890500000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 2062408972588111600668581292128904475209614173554222441898703405956297759334860646225340420934258695243863994796790530348398827661600885234675616920821154620661479224235859901379917371406636587951728537493330591175778016916265716338659895834980621 (-14876073474393718599499269/3890500000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1146324799510305237464114557268992271025968486313472162379439664161650137613354333911658067441105993031475170549749191733231374521088880721780755297901923169859794949313272035897010042204735891565027197033302683304952217742853622654321076166725897 (-14708787347148461913517161/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 676772834464584268138050561324304876218732469276993504909330612848964507942522800048136927324231534831041546870764164578793680924814276793331511718042738438345658779026812610167869966712866653091883185043143424205127897823839713195870304266301705 (-7465603664857151322086157/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 997593930130047087312572199942702824315072641813572450766247026547353387243659655221917407410681925995859925619598923421229118229448278442905841500207824797362965613214247794946231906255830252101714168600822718574561982685163606509716054762828043 (-7456461691158508179812841/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 841815229963549373374413413954089071233641872176110995914911157535045476878650949160010738511796008938057857028638957837092796114466453058858882592700611216598676617016487732574450088642364214474320341128518320934094146776768058918867783203897604 (-931505455161964635973467/243156250000000000000000:ℚ) true))

private theorem packedTree10OK : packedTree10.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 1224784147616374219612051606803176223749219697754758370520705839268051307133646815472958790971924421430637530818502455848260184536335596417910954617677977936579583381310430338273555408890284353395286631717830841526999862022826173851462272177143938 (-2989825662065275074371571/778100000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree9 packedTree12

private theorem packedTree13OK : packedTree13.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 481 39 4 :=
  .split 0 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1231689788204219443297821250616310741818100887599403931966224468629417403015467941490653983805745992623746258797591632008426513634853716553119965156540530796675534305197504143402495835668703769272998909033655243339969577633257021665656808594501762 (-14752506391963037766513/3875000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3021638923757837666642375347469614618028428034675400590020514172985725151089337988921544502184004461477997564712454344459066366273794224684659221871775825134732191248616856771312794253232709913441134770742998452633763041025220968722803496855978254 (-3733626633671478737303409/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2017205669245814915310851793189918146482912433207621984011654297509303535733128627434918556864486835883692733488888079729565527930290109861174469188929497908658755915456693745292018667178879839568768556323249005905468377913184771835405788152877186 (-1475073923651548342307043/389050000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 481 39 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3298740036729143310764781612915421101158413752451277669336217284004263367311273170810577635565801512582910021896876305431543924030037361137836761065752773599048426884661218609515600228025601888534946214317318464440390534431383135108764942715269393 (-1847686255300210917463563/486312500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2591212158523392732682700236579468020275160093697294573091807007331761531292964823205687545911742846362670224965907898803555232688597336943665429592644102768967213271976852938238231508776586443440215339134628250848314742471788565381122668699779348 (-7472816987320568286528633/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2962583080900547229878289980370137812997853829723303945687330140182423248141459460539445748590538570476290970977407974968106502821893460090889915777196227346108653449112101718394716344181498518431527450310589455378001738918210944830286655790194945 (-373617331915571616260547/97262500000000000000000:ℚ) true))

private theorem packedTree17OK : packedTree17.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3293410391771281826718730181580889108662504776235274443232897336173458231075229102845860727064420336461162145838087443115141293284049778092025042410711507774481479850280250986462379166880970436613476356822798072803745993769960773375985667128344849 (-295152165239613864069747/77810000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2878681512999198921308444575717076437680737266115404132416952922702229560959190990070090499258806452963273776681645549220429327566964938206752455052480391902828276320770599048671124772103348531114443500916794312326637011531096000950505365894177044 (-742427397045711990150669/194525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2496030758613161363786508378606821149366887455897192462243804915736741584107397298996000533208903731638203182178215985495695017820377247465049504269181501323865289059889858201281883498004648747475535556098800455891726019296220846448122924688392321 (-1481520371005064165006967/389050000000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 481 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2075747632193940762420196064349799575726207715276612828045695967695229767236982117877109948021814670058761026869630705383168606017173227790887270365963408520830003871697939047277857868365636486099380742492705790734507964648484627847281454528745728 (-7346588816141962201614459/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1564640132357747471385290057122619114901604046348524184112624674010198234897497189634782375242903449669013199139325746396243596648266470674276806381404159836047600202697642438153749646990480862291977949160965874626780060429545038097449397921775875 (-14932416238067993507423121/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3279771176624276623056963316439868008432168071276201295806743066599730633710785476656090916913489604143330316161687303305020896523383045666077691521253400578155883367815218177994927669009375713155465830328465363842753488851547506380306113465925889 (-1485560771269836285839523/389050000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2332631038888509326288249304567917305245946355699409589840174172017991051866183990539195745412911399453709750886375248805797622128134462721175327230227257684980604520810540559384670185613713110940169720259851465974063723670270624410057617462550657 (-1847788390165211322407217/486312500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1504546996505242046713596630226043692783041437122848052932030130421650696215873380574063755592693991018139873944955898363853083217770858110679728329886925366014114252539103199406417578389102803345143468320471083899144617120907190898707034279133443 (-7436755094970589526936859/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2806005234832426746812838905497002153858843779768074400218455749275178072281990179077068630559741499396947297611575965110933093806077716539752516262321799606526353635354309726011360083312794031364449444272637238719634904298217015344198257645142274 (-7415249807561793950166603/1945250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2256758359443769934250246182016919336902213701710097647698726745401441640605706550097147967700209313917254423397660735723589658050496213509921698678208042402086139911703265689518089679037712535601051979344935677882615881482729338412849826139996417 (-3735707563483170175954983/972625000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 2209327444389194779498834307915581647617227927265941981216958188525993115655667810859606866495070135815094099273084724832513193014019449917902387183168017632798473393810118357704076368207382223527266704421546227802299156039300455226503585949753601 (-1868186083424889065430927/486312500000000000000000:ℚ) true)

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 481 39 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1807125238184149530069062640280673775917419143857160088830693318707164354686698587919916269336947539114457113785404636191915514787490770897553826019305962609223802960551071905165172032208269531706788729414528858891473906742678740030550047940202627 (-594719409233251939689393/155620000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1303336691642915520946303024043071953991001374449342070065845649685349346387625976872145986474051658973324274999044429219589805463014954468960107385243421392433568843426172933398636876888229782468476304460712506046297101611619649255834091599859841 (-3713572112534143532452419/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3104640492039266925443633825568909726821269265242775664439931570257445063884887053745796279296252888939827705655014176253585790217760810651659584443674655203470326845484776387794061941197427138762119374788710770386882852344516076729999383882891395 (-7438550685737329804040151/1945250000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1826591125833579700397851106892190801117304708630024837681352926543438848519732253505623986132821451997865124268507480401108281233726287540184088239083884160602072960601444650760470766443252276485453465848656637831935706844893921642174854086586651 (-7462534839284353699022397/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1298048122695837230118862151778580793471708107955324385393307166228630432497039903974259014178763575990061607420194295389037571256401366287586575922756843211969814879449091597870715272720780896447305166749145958486988873248337698358926077126459522 (-14826215216330202382224387/3890500000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1377012130097363562936484254553125691841220526580852842943401203297542005893976924094251494843399822205688343370499956746474450993242505429661055285146555342935844029964596915007130207815129699363722324827708270080774654961980560541395093253878043 (-14831645739522685040252133/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318346760136535953359168144749355529605196586969358283339550355841596101274519193408297082935529399740516446627061288459032450201315855494790460302944727717368542715851751557022600680121239845527239073481221249271986456137347886452590772050780445 (-3717336741681480594267663/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1180753320843146197303462923076768353760611231967657762249373501843925785578367966868222896896535996957319712210798878625841232256645699400385905722639837329862498833836293186892422793677157643608896839446678054117552803717261273377443018250322204 (-3735430937556303962375667/972625000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 481 39 4 :=
  .split 0 true packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2098921534947472776544383929757029967272014953252058547162329094633767343540232490727588440657665275276402553309034396754970082785745337900187869435211677889966775972033967452538597019158147940199822384084603789415151520017376400733945340064952585 (-14943957405147791301880431/3890500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1587211804010879404470971390111282632167563503019019168128389177498767132710733892738484176660489870539145135697942415638094772953565434723757216678324073960687325862684699759582874620133247796398751989853339187123944872015099611675626742022824202 (-7435043429876791887822231/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3026397151135119108771897703129325316371697790431002533674943128597635838949534798518489485382231920239766462154182025485188860915151979180971273126766903115928680362683390473601757830083103288848088102309806374255830915167134042300984083464482947 (-592916244761657089129953/155620000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1334465457474079621753291167182646429316924989361904430738792927461892329847247083817893408922041242694859055031508525534959106962852813740824462168969488845973141895769592486602742648259284057757272340049816515086106101753863147057975805012517131 (-597453657292384642177809/155620000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree30 packedTree31

private theorem packedTree32OK : packedTree32.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 481 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2472348107195944606467760126961837815134955581920161552652487974868296109923547653199067427465117528695561478114345590459580941462137102899944335737166869127646813652264816575570120576555018076927290923875821829832985332527159997763472461449138307 (-7428587430200301005848887/1945250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2355489044458283755715451721623004002393829759729222214416551576179652848695018180069178726204475072428737891007870548418543289240291503754100242816754570459882414554006666614435462924435978575614724062433190626809955128327259426323837293953478784 (-1494286420983239854729011/389050000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1588589295976828220554412941880296869568043063882803428195176656301059106509138425264772288973350620134065261968672693511153474285066083864074718697543092030754077484545967125584779854185834500884650920151752895375896927110833994330172875173458049 (-59373763447167498720237/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2430670099734131240795845252664697654342927632096332565679042048388857751457907606379746111520853321067555178121868110139591023517755751976102113235088580440998101485993610915738784329752973225429587218124890755247955854265143948122876751686607135 (-7384154692077529421050629/1945250000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2537921230894228608397641948247650046928128683751248859053295995437790066879651697542786020145382767442393648354248540258196138149251435289741349874914887440608485317887487519926365997761693208365418292980145630832381856046278397160337590675468419 (-7371563418439989024259173/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1895745728643329399316912661284322186735825053767374490766558986648200044087317406927364509052285020804509714976553763358685879039498979130331873091077123917132004020859423881556710874718506183898223168941031649045423753034987986197594991467204737 (-2975056076477470186682139/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2399752834985760180036825501537237631081751910735029556780535150723377989869248457161241712272052357403626469982282661476465975919715487230014507233269163301394325049179553949339405800497354326751039016298173748410034324129999674144753628744777857 (-1842644453125189868364423/486312500000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1748495757546592816158870443683008497812955614928059626049119320997119148435045383302406944993424015761519462285903052973476745837852547687224850737571276109669439476352900956063731537281598348372434804078784344745730723550620375541018549068906627 (-3718494845781436877710161/972625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1445908712004878887717358912689303399800796682769520527732866398369905998359081401875210712176101484882874647232350463293921438596618759986742086153551766178057546403378857663279137752718401550384186295338031960899919839075337752329071122794533150 (-371959120921089051321387/97262500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1789216696561836524719691780327860785255149504416845740352453545431596277064295963517671407210826907451830490572906532790103737730050811727863789674085221935045296768116229408269884289345042556738401132722087008893055848446379613453978829934711071 (-1851265587586184972771817/486312500000000000000000:ℚ) true))

private theorem packedTree35OK : packedTree35.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 481 39 4 :=
  .split 0 true packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree33 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree32 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2346102251328122853322598671098744765629411821907989844996392383717049468382549471266232229056256765056630232064336255304077122089178773947289020731681237005894681489550166914145212895456682213539766766698996182922525201147568812342485227475763465 (-463946596169451672660189/121578125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2990939072745682353175620717843476208058418663621073025523320513844070985523999897358330728457457850679240232125086860505330249049228966831905120855946124654179390542194428390544830327624931207261558073271046245293574870805111559005374090330484867 (-14814500738641787450589723/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1902725889501848745670852203433910282998624296891535690945604789565239344760266079899252865720276108830394550079843178575727366731839105265086233037095664587164820686840912738850412470644261019311572700449651311296566321104034759432997767309771019 (-1488793894110868722260709/389050000000000000000000:ℚ) true))

private theorem packedTree39OK : packedTree39.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1914192425914851955875060928236634636407392314034085965611542405678150292922673436267696869090955322828419392810902586689820654850517470694177990904206208234981233781091954437710885437864145297367487568686996555961512014534500113623056865483518217 (-240881681008869892246599/62750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1210101518445280908171482308271625819024139547789815921763058841834759980248397372255348275853797912191446806754111159081222903743369465730077473570951267217438000798399144083038519208327317634111157751355520014206251856667119796501287629510193417 (-14890112942322588981526239/3890500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1432268481027550736280929154670348526312260864130714343680794365939438969913875300196578242182958153203706226695182904341820986488944686290510610048576991063836174904156076442189582583179011566786053994080564448610249353903698922114768136701710601 (-14806929817238580330721701/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2011969428583876204860143397183635049854834750546688560256368170140645296439848127715081885862274567089283464672628651506686778623641789776781884297677517843339350803448716912859465461077753855325973664287554320479983750020044823902279513478930697 (-14895543379499823115626591/3890500000000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 993598617372839973663005742248540427615321614235975564876645314777224131697456055494482487701284708284065803364848022573094508095214954009706094467725505223615238005543163647534146777597638144358000725437166013102360359452648382577169166665466123 (-14898237015581699147893323/3890500000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 481 39 4 :=
  .split 0 false packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 910570403080610694889072979201359444626488021884831799207720179834287521279283423144862635546599808665392572060904376176624098091246059663436324299035104100285169237158462127427191406971615683762451388415748278949421478408269674292173654726746381 (-1493499321758642847703443/389050000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 481 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2178800414766735610224584459680174823662356612996140572967219694972154859879616267560491267880998885912812331802735838255478777861200212462131730247839777041869148037023998030039474612372099984676156609071201053786063896169790744934181889857044762 (-3733745688681040986071823/972625000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2080906305094234139843615821807267315022179391436822810759342316507588644285512724643932686195400356474595658010836836926241261594293174633494295069064895950405135150670615756755736910722061880704502274214446651258308637063585062414923473079132291 (-461583945329943369509043/121578125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 856168808250538725668316817997574024100948336448622324354878504031070536349529931562870273966897890345580698264656588799689644948920955055174424261466763706971855326424965176788468996942332444312648621881837469898414311039558808081481260651765889 (-3713849256590695472451117/972625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2141360894213477919099878358513102708436111277480333178850290513404358887800627806362889194850469060779328895749245078477333510611591417419335376433284055464375461329448937653914882750215920636607965733929448652862641315236972250661131640251064607 (-1837561318420883737507029/486312500000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree44 packedTree45

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree43 packedTree46

private theorem packedTree47OK : packedTree47.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree38 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 481 39 4 :=
  .split 0 false packedTree25 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 481 39 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1039702467320615228067111326091274807981284865396613463200310572488522283988381236127931808907438452521630549454774977916327709889501785109354886522130299870378373770885634409544238176735927432698034676353648575207268138112732727678550594779631746 (-115653693407712504968751/30394531250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2672090563287371199232781963914739441009498024924617519432003536630442268621392774227316082490740491805703439711600386952365081648900290338359721112091609613796575114824074065059128815535891585156379164369220029433643971196204714518365177599639682 (-2958715373663960207543961/778100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1456702846884348823102823283978780191356540511416934754032064005256883710951079109391168673238193496849533156686773496306508325817421866848375036637824185278834243535534787293600037510164215263984785842399024920782367446293599114905943997239193730 (-7410154567242059295546813/1945250000000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1321007086171634917696808566413109384327336005482372377048647601886386470805690245519473822136600146938536169563139714406757021011899384550424061124899669468687611990508451876023555819553715178573853980017721923501180726821375223626340980132782370 (-372554030638540770796659/97262500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 940499759815660354617706313127247967468156499772820038749649872627631686186538920654694514901678883178848175668047851120861851173535472837113743361521958357887248054494773286858014075841708320663617154562027058207161277144143021507424674665861411 (-1842638170958212802993061/486312500000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 481 39 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 553578532889334430595221731952213243417335961005602526324344362061289364073387292633768324147362547551073363867851346752340289852930104380609737942849528789056977913661906232901944178298301309738056579403068156429473697078473276679626375932223778 (-2967396957115729285333467/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1574868423699952210376741531804415342884351761390307067732239908526261778688191619992994150195446694322004309325242816668556085617947282705991029324262138037024393775520536391239591391956469409000933866385461417636513870312412114021806126394597666 (-14830404588447681231510633/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 674497166163912989251052737048939496667589757617700797901429587329915184760562915339978065809302883771730430763477545448568921321444633327217642422810472491172448918332509217014010933071571808640082568682789307690256281108089045864750564796739875 (-14941159743851859938628243/3890500000000000000000000:ℚ) true))

private theorem packedTree52OK : packedTree52.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 597557005330491295165674700804130198715248295900464818383743630830454161847432004814908165158768073772306019135745250766581926479984332910863588568623751696083745579216759871239740300025026477779112011695455392034158042709302812355448729755013250 (-933067503779275573899111/243156250000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 2112548221520484594650021075809365455464538966086015429376194619299231009413018520469998927908916714546140203018346826380043620935641510657433204664450585226055389514718397564946991322327912768679402071038374063453420086160858480062122923900203297 (-14907712350158261887132179/3890500000000000000000000:ℚ) true)

private theorem packedTree56OK : packedTree56.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 481 39 4 :=
  .split 0 true packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 481 39 4 :=
  .split 0 false packedTree50 packedTree57

private theorem packedTree58OK : packedTree58.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 481 39 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1284569851537820431578904560426010490614886954005267969214047875951002119736874289509065155720154504284759352688436222648066124278287849694645897717621847747588941004900845389388740508154514993648043817221556998970932428187367911837416329705459842 (-933674326251146749124313/243156250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 785489365984032608407163558387087283689122860999185351085370575825230418191547825123377621164150885757818178092260203094253736915684612596614350858858199567144624553874403790673449478779482141396397209875489677619560810417551953311851546346274946 (-7447492570238827755661281/1945250000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1123920818001387780194164612878618302480586081231275600852331397347573117595254841894728780723148676561536803537834655532526234188969876707368236794700956718513578527033100610959001427938857434515611165810495870479726182299107912677952219148194062 (-1491119489865040567754547/389050000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 858301348663285627810788332125886611110900087718311418023229871095671200103263135202649913195896700115874041080410136984694638700791108997367407340947972810317355708647496191195774871783123737626511659720393011527009590095816414517495720945934626 (-7473344148581474145258609/1945250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1388279147016008899773239363966403710896571263832980864335270422221596377983135008525645500109602008832710626539476788275739175334255746973114492354805688961723800006445780261104927503055835367446080975284931574995868765265782717631085942847996195 (-1859345145957373999733673/486312500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2814673861970621812895509772662916599059701049756547717643703584042697141225745295747257494824536376145834531010258056566220786088672457054198332047082744477698530384008003094380399736557233741925011588285805761624651602661823534371396582025674882 (-1481679100960664916703893/389050000000000000000000:ℚ) true)))

private theorem packedTree60OK : packedTree60.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 481 39 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1019682274924520339221674322112404467980523158921890858205691316045186253124540839454696267107888853924768079961190430958111376098104660021591898735456167287675195378965840333809372176748715480599912026280284393112451871540759582448701712173719682 (-2989827879989261435231943/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2307785808736147247108504245407406815233191296769830174151480937778274115402122906846818775353238832730115204317469598507123064763469019543617332456127023237652853915246230515504434564500545150132069594225251755026482221691719005891928297059582082 (-7239441390213053897990097/1945250000000000000000000:ℚ) true))

private theorem packedTree61OK : packedTree61.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 481 39 4 :=
  .split 0 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 1361009260115491664489691743513130224306613466881354252910588022934350437166726227051640891556231453173730490557247231354045159878598928615185520722768304580789181373758664360769659705593005819680121567112366227370525474973136542751035412733259906 (-14881214352518764431150849/3890500000000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 481 39 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1946380129741206566601067233206950411441289381545959001692961248160270843511677489984881036541391843656083453250768888283558656086126065479889410344962481278841141460586579734638109451415837730129910732320544264274916488091314416892161147453514018 (-2966383210133237414301729/778100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 969193241750666701642276155280528648848283829686239029300086370449481838438575522058616389418453873849060967387462453363853205737460543322380028017953512935426549957930535474255017355445477310437724338277656162329841810926822446896175751945773347 (-1490878313531281395387981/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2340360622056648224779970119017470754763633629183017692481402569531517756154436088659941948338769654410834945877814059600009798934084097511957548093022778395831141613113801943095064035511715606171315007218571545520297081432158506746246561141825824 (-1468570315845078431671857/389050000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 949755250364743521993284282940953267649480138870668539105725568091036536358780115907854883731693344637509707497636375416788103812292772126942444770979758925510471346602213356921968170875510715818640261530641349348439368827495293447882053703164193 (-232971405202016801822073/60789062500000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 481 39 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 719980343783871279628315955398505588570409645925734478168612762256972085242008307800149324303518185950349507338564348376419182990396860745082763070951443647690825986769061461248499526556609426915475970971065648574727044347381667206640712828277026 (-14903414847366693891261711/3890500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 842792302453417047854905890832646966463248467608418642009684782378665881878887537877219030404297799791953994017393575484920041426516669631294290718498080510095921466620885607307809433394953113138823116249809618877413898895875544741747495497072931 (-14937980160349094911589217/3890500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1429754066553864256776528829648197803020747199675945849511681374347057021519456555629573589434854769726512537879029006814283948100842594542399820547250784769775878904091027487982036979553902129554603261897213506257924362586928725949619195661648161 (-7407492499936011412164117/1945250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 632484143070709993694294766653678752736017849666991282939466292993627566117542498119013575176302066000199203023188091865263792165559181031700066837467336840551936865118219375563361904024237865090387907424273823603700069948361342705191558498427150 (-371466204411415995310899/97262500000000000000000:ℚ) true))

private theorem packedTree67OK : packedTree67.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 481 39 4 :=
  .split 2 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 481 39 4 :=
  .split 0 false packedTree65 packedTree68

private theorem packedTree69OK : packedTree69.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 481 39 4 :=
  .leaf (decodeClippedLeaf 16 603790322525596654210211209012749565244911827936413857658252502511597390878838668141682309709406729447787395712634276584564523462560193216276692785292942374837497726836233260056592822166386986184419631841441044238367978330684371035579114347041032 (-746644777273243324898553/194525000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 481 39 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 481 39 4 :=
  .split 1 true packedTree64 packedTree71

private theorem packedTree72OK : packedTree72.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 481 39 4 :=
  .split 0 true packedTree49 packedTree72

private theorem packedTree73OK : packedTree73.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree72OK⟩

private def packedTree74 : ClippedChartTree 481 39 4 :=
  .split 1 false packedTree16 packedTree73

private theorem packedTree74OK : packedTree74.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree73OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree74 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree74OK

private theorem numeric310Collision205S5Grouped4Support16Fast (p : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(251/80 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (251/80:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision205S5Grouped4Support16Fast (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((9237751389/3890500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((887355589/778100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12472278944403/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)=(12472278944403/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(887054976683/625000000000 : ℝ) := by
    change (1:ℝ)+(((2472278944403/10000000000000:ℚ):ℚ):ℝ)+(((68824027301/400000000000:ℚ):ℚ):ℝ)=(887054976683/625000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (251/80 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12472278944403/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(251/80:ℚ)) ⟨12472278944403, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(887054976683/625000000000:ℚ)) (y:=(3:ℚ)) (p:=(251/80:ℚ)) ⟨887054976683, 625000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision205S5Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (251/80 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(887355589/778100000:ℚ),(9237751389/3890500000:ℚ),(877/1250:ℚ),(2472278944403/10000000000000:ℚ),(68824027301/400000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,2,1],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision205S5Grouped4Support16Fast

#print axioms solution
