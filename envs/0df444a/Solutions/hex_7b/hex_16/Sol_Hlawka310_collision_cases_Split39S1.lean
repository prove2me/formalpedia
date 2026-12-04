-- Prove2me | solution 1 for Hlawka310.collision_cases_Split39S1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T18:56:41.69084+00:00
-- url     : https://prove2.me/submissions/1cfbe694-bc1d-4022-b17c-3c1fdc3beea3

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

private def gridExponents310SharedP249D80N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10115319803727, 10115319803730), (10231063560610, 10231063560613), (10347229550057, 10347229550060),
  (10463816071566, 10463816071569), (10580821444338, 10580821444341), (10698244006902, 10698244006905), (10816082116750, 10816082116753),
  (10934334149981, 10934334149984), (11052998500953, 11052998500956), (11172073581951, 11172073581954), (11291557822852, 11291557822855),
  (11411449670808, 11411449670811), (11531747589936, 11531747589939), (11652450061005, 11652450061008), (11773555581151, 11773555581154),
  (11895062663576, 11895062663579), (12016969837274, 12016969837277), (12139275646751, 12139275646754), (12261978651757, 12261978651760),
  (12385077427024, 12385077427027), (12508570562010, 12508570562013), (12632456660648, 12632456660651), (12756734341103, 12756734341106),
  (12881402235532, 12881402235535), (13006458989852, 13006458989855), (13131903263512, 13131903263515), (13257733729272, 13257733729275),
  (13383949072982, 13383949072985), (13510547993376, 13510547993379), (13637529201857, 13637529201860), (13764891422299, 13764891422302),
  (13892633390848, 13892633390851), (14020753855726, 14020753855729), (14149251577042, 14149251577045), (14278125326608, 14278125326611),
  (14407373887755, 14407373887758), (14536996055155, 14536996055158), (14666990634651, 14666990634654), (14797356443081, 14797356443084),
  (14928092308118, 14928092308121), (15059197068099, 15059197068102), (15190669571874, 15190669571877), (15322508678641, 15322508678644),
  (15454713257799, 15454713257802), (15587282188797, 15587282188800), (15720214360984, 15720214360987), (15853508673468, 15853508673471),
  (15987164034973, 15987164034976), (16121179363703, 16121179363706), (16255553587204, 16255553587207), (16390285642232, 16390285642235),
  (16525374474626, 16525374474629), (16660819039173, 16660819039176), (16796618299492, 16796618299495), (16932771227903, 16932771227906),
  (17069276805313, 17069276805316), (17206134021094, 17206134021097), (17343341872969, 17343341872972), (17480899366897, 17480899366900),
  (17618805516965, 17618805516968), (17757059345273, 17757059345276), (17895659881833, 17895659881836), (18034606164457, 18034606164460),
  (18173897238661, 18173897238664), (18313532157556, 18313532157559), (18453509981757, 18453509981760), (18593829779275, 18593829779278),
  (18734490625431, 18734490625434), (18875491602753, 18875491602756), (19016831800891, 19016831800894), (19158510316520, 19158510316523),
  (19300526253254, 19300526253257), (19442878721559, 19442878721562), (19585566838662, 19585566838665), (19728589728473, 19728589728476),
  (19871946521495, 19871946521498), (20015636354748, 20015636354751), (20159658371686, 20159658371689), (20304011722115, 20304011722118),
  (20448695562123, 20448695562126), (20593709053995, 20593709053998), (20739051366145, 20739051366148), (20884721673037, 20884721673040),
  (21030719155117, 21030719155120), (21177042998737, 21177042998740), (21323692396088, 21323692396091), (21470666545132, 21470666545135),
  (21617964649529, 21617964649532), (21765585918576, 21765585918579), (21913529567139, 21913529567142), (22061794815586, 22061794815589),
  (22210380889727, 22210380889730), (22359287020751, 22359287020754), (22508512445162, 22508512445165), (22658056404721, 22658056404724),
  (22807918146385, 22807918146388), (22958096922249, 22958096922252), (23108591989487, 23108591989490), (23259402610297, 23259402610300),
  (23410528051844, 23410528051847), (23561967586206, 23561967586209), (23713720490315, 23713720490318), (23865786045913, 23865786045916),
  (24018163539489, 24018163539492), (24170852262234, 24170852262237), (24323851509988, 24323851509991), (24477160583188, 24477160583191),
  (24630778786824, 24630778786827), (24784705430381, 24784705430384), (24938939827801, 24938939827804), (25093481297429, 25093481297432),
  (25248329161969, 25248329161972), (25403482748438, 25403482748441), (25558941388118, 25558941388121), (25714704416516, 25714704416519),
  (25870771173317, 25870771173320), (26027141002343, 26027141002346), (26183813251505, 26183813251508), (26340787272768, 26340787272771),
  (26498062422105, 26498062422108), (26655638059457, 26655638059460), (26813513548694, 26813513548697), (26971688257573, 26971688257576),
  (27130161557700, 27130161557703), (27288932824494, 27288932824497), (27448001437143, 27448001437146), (27607366778571, 27607366778574),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP249D80N128[i.val]!⟩

private theorem supportGridValid310SharedP249D80N128 : supportGrid310SharedP249D80N128.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords : Array ℕ := #[81725326295188060074580181620086183643803818418595343578109274156486632897112495783197960657107254307512997939186422489665002898925924410402647614535512138771222053432615891726074702462098771921690432502666688805585768306255069826653314946768033600060309770605206060126524164825903353836557016450514576122507667507260634232874336286704064017880328397791359227698352680456691911058380036546521043454014582160496208,
  615120287884361163238253266697754206628043370473281076937493980337394010384159055095851510864640378882227396968577467852525580647627956539213414187808373551159413546136425966051796487594726842177789842346228676434356509172913529306647603939339460693776368450288235689571070736641310503298782967976423158688126652626740097116460184525232340463998639252454835593142482600691596202311063440245015707798817903004739102,
  626845418013823975122316800338084345611242400654449454557982510206975258550244392664431064005273317917105158596600312581818068803029690769286668558652712867766087521298833739613070620890000307440638968630055045975896573333186066783325628497568196190392704716746848904078640029782170656503789629655537708734655112311253442559522276179909999338891287304793936709273796661840060800720999105439674890663056807531472424,
  689877864579357315464413054799322345496131275971133876347550663048893360475903217786648476800856326843436628137543641267177643372999475866160246739982598649680373002005361754630018531181363421480659013370816523574790874073975939487001315594994354170709385063060444776866462768133722374795071217629897061891345297865856105429852724232842845850510892253685405527719232319610400814271163431538361468890476066779583090,
  36877711492590969145879392889628831387206010413337143033419139180474379490478269360513082782383129169538024747433153282964771589405262243967860144220296396105260847906230682389568487635641813612310091424051187105618757958557446187561778466253767985772242235276763426468757758437390774389910730333172447868077029414241536058583240917468517041395751994962781160716899233769019083077927974247061176625791713808902382,
  677117560309599296878209494324704649020829745826232001763122910030312892643142575267888863520886738466116736772209806036683741718889973209885642139104263328154092239603392531021909903192157921686158782150641537331194628832677923986562862828918370826078856826767535845522881082666184882426541649650499228868310109970155867819655611470779085176330899473884245600635305222719008490128022140134529619347168344062776539,
  615212954125640029849002063493816122161827503581147274485296013401867829955688355599892188855313147399709227560308156200024028360546065192642755399936143317511668036329557192252524671640793529941163239170435883606304120923935355525195481351444715535986138912151080957931356796364830298022037232083164207570847945543805692457745114280766369165185570322585141344398590160078180913252383012983639672906771221493281265,
  20473390004180046092832707181129343204680978250035626789317610933121060494690001188101594910585070318289615110872849436380795098534735905159723225525586933187125686339709459413634539109369368265086916527868291720629117192909865943742360627770828667896865253848516821073056996182995423519441929846733920390331131771888205885520728687647270173533326857344421614046772759202798005623636742324696964484102214947901081,
  68981904084208420345991402819506783412767541209311882203533027642059881029886867834981791406901275269382423679124254267286682534391086651543147010184695679896348298337472123963574713495213054600991683200870777615946996739162906762447006325720061619039620047142602010698843577208615315744547628977908696344627653045477212090919553968925515034595095180619376221143023495132253207596176803768802517358224527070096518,
  48909961630075195414346328870461401027426365724459611861909198796484284210933548458385877072156095346418296331761392092318976564228616774058129449087852254312686637354312043215706178204895276678591663655204080101124158221837676491873095629805260298614299281079578136280425662029040249439736891517464107332532509691805479973041389545328882105117618776936520936247498527923085044041910362579544820533683484212624784,
  677409996961990848063897676667052595357503520110375256474814700608589004147738978086950930969696512154670974211449298391463729545988750198567328294153695322235574316582384796269314897996435064894518098085026352525692629324618827438782800215574824392704234316718680902090108841159726251572631185725797508733614532120557077052896377119018296476677784515377797937995166413108160208658166164995673805658771480897969067,
  614513432123451620484856474044556083676309960458008522328283831315090919589186658846855167730038412553843510083058114144549752527596802790702113292204779926091983358572124520637378527484428793003291009526660619817404523199038773950000870024025643331940856502231725553518855352365793279040594031854952346674657314187946934744942328439095289729525667661244230915461274257612447763129591417460651642046726042564542251,
  219415068483764086398118266579138567339984799296813479393083901088313875502544562505458460546378060315991617418157250244594688707471539057192188171184087796169516294937147126635877792287026289537271112737398016690841952111430162263697172226307242615871282776902481137427823693929392313513849448541286210052525246632007547395006160985106132063229589460444658312242437733667492492792248089402324499536077132592810520,
  51020220284804045158174560991939515143246577346940378335355390915876455168095586575387670704805321286715711522001438011953973190015350208482076351957404872302245191661458149734488316866155413638043049175437383459657963750623476793281242547132130634132348284341058331752485582776838030718409548931158651661246007613430784298587675086439314625018753193058231366380032487010913482022532282379340902901294773480276001,
  6822671106844683071119516375900261971310323863498641397364705400722535796824820716167153931591385334140526804719947564493654284816433357990925202110062365925660156121225403119036734997388035270571107383351163396567654745149068101466212740765870498697251532432543199307603847114459814630500833643023398438454269834235766122255742946210846011929499742298945803728232534034620589631016209053344171573938418816280663,
  654344029263291199934453078737760421890019556148417815250487978598623702870389239712266266298790668377893005103298209464513450817091697522192100895794226864629750419568785199572863780714404645625333366936852885214117516224482975917861085786920097623017164491410349717696979850486139568119697029758892328519136110815008233443045697492635014488168240092067438041164053679163973855277708081532652281989910212571195227,
  28196224401753154251461889318127928936210382617169218408813665728630504982218541210366589370368345720140792080325952047027126144807398546241655368631215544443763702580228343407650416799870510341747738458566112241556063287136494443524374601541537401912012911881495851187138379015041549335647398022483512693259465038467878694910900574007854189760743562936347618878770052430380438903986835442121066628733462866425939,
  618751255896276791701665646170801981248591942835610147921337572294968967377037549401408040545151452352834253903038233655184749210246523588059918891662523599157166871890438672266180585652404865052708106040140353222002335935933874230387710751221411794948758615875903325199075478333830642692947725777457526358498465258325539589791315324936032222711400704402866427945683217678024132081163455961977891630538941692386521,
  158240858127967096374323555692274430855316836399434980969383916196891257219134098221964316753623675708408500641968623419147210797834161144246376273065301360226061051903390043588032594610444410562735914047362470690720774567338251352743958968087481899338551123627485285304980454229373646768870520004903893254081377209923130019612668981765380288478133467897959040686997482859151436967656960258324286488294718677873710,
  34603334648949155322837241825630928436801775873175312789308674625656307890663023718420582327125138154521198476753926756341633951127481289906376911500338282432749938416896654758798927593664847349672916646380625446510884910441461781554598401920609844782709436496286905475140614422174300707145669265355018323771623412456183734908027447456157367451662173827160450580795703182609377481048900273680042083909328869610615,
  624712453085607359847301210927825782937747477104060648217699280695510857860653626241273827135133131603043448844912118896929392073745874124274666205356099754753823688157800045915164159272705489661308196576464060932898726504254881554324582009468279820729634641951298510471615570526228636023742008242809949614179024229126059543803303499819746855205293007814351955003039337141389777290920566668585239269834598766524033,
  754058640267883802663241401160168514101752891788202831419984654456601692837352921108505900208739438081885583126629214465216215680265154270371128306481978273555338040886153859843451246595328071329966941187586029836849418204974516305340517210824220804053297285959519314481751352794529510544784725074156007746128392405267311057150994134096267908011752157748852244507956481374624593146458644704379686515035762442050881,
  649392447741875974482537561030127759809095111147274587261220742086457301828478281473167475145053251299415006892969374295526502302650912744792394587968150262164044108874765091082355894897985252735976388365911176787211018498150581388252384118946687607400888299852090979193312735831296982481253122592944811618036421832145243609043577962429545970996689005903317987457835329251692760749274631977593432350823978118596024,
  745379966951964472359540702322448721897607325291871825667952549619594796943049848277544329576265057721255450596767395303723448823755906184518940582617341015242252892231333389382981342832078472635110106379413939761823234401934834470157821058752553005153528555638390750917238091875505383031369778221226171310169356536923101311513337312293958129877124201259815590192288206076662648534434010189155055257091086465836996,
  781783464052768519211568880801952918928341457224804476712415184168318760591009202686635951608587317492825257446436226499209803467761722283377089617795259483547326294719440294680839451549429035277931406042952672770544481111117955425883771858608605916209013998695679935800919821544005235062467978736695128875008721105618112606166289772807955999888024346417753642280692467649561142997951870733417538973107940012379089,
  237641100432128870498767913991053163700962846743402890015910816002257059711548876282308849090430241153322469857796935331832978380509277949936664880353516839260484188848431030001093537766295051706003320324520652399837691857487524434209105240421436548378051837681784536142816874253101443098380267193260807488166657563948459103648856124356822484109152861663393521192629176388574504861539204185323755454570009498522871,
  46621098805949703998584417100509434962378033882958241090178274379716493138782202387373621970269931932538304944288465436025315505370158914449327434174122568362148945871374171957622703246299573018934047011410049081957025660907069164309016148360193573190473359866188147754012665949560861088747650806235006103994336810749493526725484886875214706183891580818379900041140233684705704464409145086539531119023131239431403,
  18865224439255041341012536353485342174702722476191614853895056190199368154768008331976822587932567239641487261254042981815371273522950586037569705086090518107320648547198829754970512011106301677462258824981550408056617967244315469082241939527397256533753582030870968459125095219107956933999890069815354497830382647968368628686969351896063646956694692118118238671020987424413018098446028406163495985713790487544323,
  117804308972147498245606011207896293191624069708684406083497799228118530105470481365989786980686682058677132246150532873596083803474817036808770821677197492942931044275478353100529649467840710872350223626076658460526977951947461936593709320516008859493063783024021994359482627885218176372700254748385335345333763354045890246869944103328650716191712015537236154063565790049002468803301715437125541999763962602354323,
  731450511823734433450950404442181000618232324920204907641810049961454334664308590266589121895611917275688261669952088513354707272562207158724545932415756802183213991572338161020060433015142514454588390763830972666930042111438820187243680756216745390471963872668123155391340992796300792615143196162246815047987035363145799222784560311956388781451437171376644429115006975285422766599403019698148747960185447375795216,
  683502688867507247298547461205698748867984065100678970836444361708725769829971661212517001053875032223655540465862002205610620931251911520682740152548144320593329578759867352386225280405779717398878795903660202930459112553821740426361180620357754985084500954325163276364624473389594998751432575005144699426073775043705740149058701835847564085958306735423671768750900745405775304593165757509448086758887568963157245,
  769959050797097054030834453294370413120163132822140500014970778756629514879369924840297020654458086361999353287211801563791862825820469193520956224568720836609889417744739643184618478722323489782731049431515512545113396002852405723679550585886346090171402531670380574629945412023815875603437529566500696277705336210214025444617466416382276573215165415605423666853945020482200924535936931554546860665163245537141733,
  788044660757777635042776411620192312520400206224159825679821161104346546382138393891021447695770900997603341403651646318014148461759494722090764792384081327327427805227340191736783709209230451525607188398152969136235837421506664033993956651443103823970718071911007835581260588979477500482441925321475023529850431582357638535686167962459207496928460193604295031290410345858980920002092769004171043447229494732633132,
  656684702259413699230677461556225392888898212899141739020158251109487278362849056490604970200424034468855398705913743169405748403012341929883519975189478587532427656828003209050005909499161478545387155461362561069687468342099439663746194500246764806571221970483209205083700082203281070050303184706952882775231707762019412308641111626746683528896358743970933940537558610908464391639400116094742455602264076558097448,
  755025428705547081261323135177675173112837323919246927738835766671904885518909490448986784345870949959450652533992791875651382814536946818723229979405856647329930608822338590672900184087488490097664780750398809435734094464999821328512967515190878123856196637822871867492446077307496595899706990514177626184367969123412012041810025695419372574395887597053112553712343919731647316607346851668598902021017578207580182,
  717791934027253964570353459441395697912291442223101754467339007868537472608723342978024833943423051312590289506868085111261907705857510966543428090856341363704424667306187007228412510929119312193488806419627301712222559163430593997069967907102915018181740361265801631057355934986631957081375379090987445953342717901783311998372909770617671769364457669316876338770584134714820587032828996329892102285454571964617554,
  109383113898638246101706348995044483546615512592795456363028165582841136275809067329940307086274688657258152654619453417411660260271089654382596447267133698230811700942674281832509250900531947895295233257699227356017309178729221477760323020552288033136755968937975250477949685017836230870661578695703510684180694427819630655975773303511066060217478013543729739255354583440067113846912277252987966452961605322823969,
  768619914445822271360747108723277138636238431821472538614934235017583932433102553127225276038083707513587055001905440847866364597507101496844423024050152941560021778342025963897946689439573930294702244527468308194610165267884163110289469215254432631091321120551028408794707198492717586335657591458955254220376769856250813909030438587628960985428392703185248872694738391643584575395902524683540918021805255427162175,
  58551921404276817020584263430387261473991468296131787265837107407076200352057894430223698857922287288411439035855920784115702362997661444098287508900680903755394519368977235622335320728737486826502084037699432265670757251173086505276914662053152071557985181908113679400817156605309339182214386060388595507566382864934857444605500145036903727089879798551264065754747488366236111204484911823745560682641485494820819,
  788403161810301477669301514548171083491240857990084796335211069762157923383074270538719490206815396904050485158680968225197622813569534708225631460674298142890584266844104633011618563468432674462069471402059752731370532311835596400759597066823104548215341346014002590355040687272218642953654272255948657922674188215560728103160630155661177035350604917524515286663015229704286466739313853908996967301903311547076736,
  99224476504143623583991599730809828016734733671688208500593450941894718607343998188932167481384767819918201641932594875347516010581901604282315999396830789354425166889712840998711793231760016221735769294595138617810132822650757148509992312923582196539055628084658849121708150866633753703146089034081789620294006491756182663505251692586618507587284603819079456288949584101739373892700413041352209724405931368955201,
  814996145330119287575141774391707370528139783039425776428889527007462464482487663746109003817668934515861439662531230823764990452032600651129809868978260143865531295393632049163822648109670917142950403138867945157654222376536293529656401959090012134780906745099084297344233091813303079187721581956489248490022684352827785689046303547805059154461032731352665415079442007480620609889017330109395060246882167713457677]

private def model : ClippedChartReplay 128 672 40 4 where
  core := ⟨⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N128 (by decide) (249/169:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43215502019/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4865904711959/5000000000000:ℚ),(613479209/4882812500:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(613479209/4882812500:ℚ),(-114029253497/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(566573564039/2500000000000:ℚ),(8565469199/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4863209435053/5000000000000:ℚ),(158398315957/1250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9476641937981/10000000000000:ℚ),(613479209/4882812500:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4372504016977/5000000000000:ℚ),(80750204999/250000000000:ℚ),(40132069089/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8666489486559/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1851644493951/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(168649275927/200000000000:ℚ),(2033783241261/5000000000000:ℚ),(114598360219/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8762525933117/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1030764494937/1250000000000:ℚ),(265869644961/625000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10695443758049/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(217870836087/312500000000:ℚ),(1325294409419/2500000000000:ℚ),(254056970251/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1807880855761/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(2033783241261/5000000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1799713160299/2500000000000:ℚ),(1325294409419/2500000000000:ℚ),(27071083839/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8501519147459/10000000000000:ℚ),(801662750269/2500000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4443126843721/5000000000000:ℚ),(380210082747/1250000000000:ℚ),(288349739619/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(179249147477/250000000000:ℚ),(333129023737/625000000000:ℚ),(4286596171/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7977887488309/10000000000000:ℚ),(265869644961/625000000000:ℚ),(147649777513/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825740924359/1000000000000:ℚ),(2033783241261/5000000000000:ℚ),(202125636599/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(360012133933/5000000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3788084488933/5000000000000:ℚ),(2033783241261/5000000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575539308923/2500000000000:ℚ),(1273363075767/2500000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(13762763673/19531250000:ℚ),(1149300114953/2500000000000:ℚ),(542745769461/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2880897962139/5000000000000:ℚ),(1149300114953/2500000000000:ℚ),(970992128227/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(71479226191/100000000000:ℚ),(1606044757417/2500000000000:ℚ),(67086324823/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2054998497249/2500000000000:ℚ),(1070009072469/2500000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2500030278871/10000000000000:ℚ),(871467309063/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7840985966511/10000000000000:ℚ),(380210082747/1250000000000:ℚ),(26672349211/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061018399277/5000000000000:ℚ),(1273363075767/2500000000000:ℚ),(189217237211/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(67425031229/5000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(67425031229/5000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(1161249596157/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4091749607343/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1161249596157/10000000000000:ℚ)⟩,⟨(4091749607343/10000000000000:ℚ),(4091749607343/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 537630465651082125139833847503845381928510152167070330387612500727308466852225547072772381869990601516769552145100559000246418122449020661855082705467789862389839248627782507047094281487696880370455988223416127002501115330174926655935607845273856 (-7276193685590831559483159/1925875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 706327792608000355275480795006140829790258769963099874747636875247219291648635286251761852502144174004097842155212235944211399361943023543331140289985170318324664741580944888805050576570882279780361854269674795941571755084940274891319795742474369 (-28958626700782069842693237/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 678161865221133418338204113560164561424443020878979232973099683886516080673665467697947439795606608689234492808262231062437179819846207183472399795067990234312371801094720967204611204990308023864863836426713937699534470106088329232865906936856836 (-28998031888446927740860749/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 152357358307726231865681360154233068964931372977246581551399478820235660426393559969345683835671137908734670948839610819827184846021286591557705386467871594771349150417887175793837581397845013369924894402594138782541309649126882939727865689514246 (-726671987432340813137301/192587500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 339216455153818656713077072562055434733868782363241451861136821524153842945849844610082368463527536934217185284732885560068614086701087816805668022012582913297815011130183377409969002130714621407500976309553154598822030469739877373425642453762304 (-29104949378074679165331081/7703500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 372955097462171402692452128231290588456524455220499315065957796349235408723912712527005053243763876247531502061208868864180075618678155306899789773279565282033566642847750527947255872431722659719383834024067071495446050260460905283387193387729154 (-14469816385409880551722689/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 458307765957543230286220953206338983184134487032314819410756355929969869792480514468739908096474369631050002354668528479070105009831706022351784834905700154323599510666209097739728951458721517400864459766495807087054551948738691056045698656583940 (-4137165069395990494399569/1100500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 301721897434559348767250600152342254972129290492499741214788781037177513886026935743122520217918983786352755894234075206775510669936689334264583185703505090145554723775341611982191526808013671272360226654100254401208167527613888995687670681846023 (-414931310184511094628423/110050000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 11 1160331239295065397306298572646781731946138905520906410518270200922632227385714072732926783021144560992195922060992270399571540266892711803568970658301494403951185445121 (-14549162562001729347435417/3851750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3063711880840142203142995990145323138444852739166755724728194060158338070393669918428678622535203276267489823640162059492903876724462935979863542924067053028612962145558493117039370851436685651453995769209256394659052551375698381162786447889613067 (-7178532661488420187063803/1925875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2903124865047322068722073879139001541630088644559431945537174206021749903126279907377531299475170214224283495394210811125835655515428220690907093404836771549182685474614238516608092331871597402232608256116843664355338858459059048771347406224543874 (-1452703164557283726982533/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1582707716543057123527718754066144282860110893998613854297317780064325938502479782039474209571580807753628221702647255486325836308767282075604309826425098239664855288778776109540581032550215555305604427925396189401213423062154662322566839271915651 (-181784057169600231192837/48146875000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262684337546159205350752021853206401473046176240111682470752751786826553369168034912745293337568914241194941979674500843970160747991975258190041372732081542200606081974824141940325799960623710484078714863868114186493973551268912484257608019349774 (-7237154618128816959285399/1925875000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2191875427333151593740190660547365447942481451945775310402651525452162976099686063703071542334252843990336434867646045252235058036596962381072132074860750325542993697947026053578035664726770320798869899078247148058596016480745290943163190617272448 (-28837828763418463807415337/7703500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1122499306721409858976888046757062827667372350511540362976864946151828482639418690933103360785674557198205921106069151214515265547021281371375974807821448112299010287289957740251159322419541835782437157170505875551815885688149528708124046195769617 (-14456419539388855118645361/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1112155419097747631160990977827380351617454233818836187924181923329003962667685587814957367026169433716010909643620312073598864880578391237609323282227475377442979648331438406844262442969374445286867441716451872370857164712155965928144869270307085 (-1454368661733239287673991/385175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3183005420019088969838635307905429871361517350338954443892645925356524405941707573561888266686618727889995080080759020045855865325025620180690652596944912942621117695803185977652016113473975213313771640717111646629388835841227448376597888511852815 (-7274581725868307556193989/1925875000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2642296494313900823454497632284223204932524102175194530145940760652935815895659300003074716843366178802197136649853603135145495895892830062008870293825610118533272924173289521084721661861119796048917048532783892379888514069668967126117442477117571 (-3617716980880252105445913/962937500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595618726280134039144745992595723488303125547642915319519643995329432250975795002912112642393986968512981718718069782892013426920674709763279898801020570715647661856506085666959152468995200410332406666304425081137532758662316510442708799386570883 (-14484462628142285774012247/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3245199970201344630252069104305052640949330666644270515283052207365078799390059874375124504838518028461257936820844424973246436233758968027447341808764626377468871513700150011475998093849432581980942728955017825694004661444703811741140702352584980 (-28793486996187755336750763/7703500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1530812070933973623888407594659424365934158707489770179332315034554295584939438859162168046437892258766830900435551428643784300502513578563559524918607444272746512696839275774711226676088521073115882002185412648401950339616557630727055884998389891 (-825249054384592868592873/220100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2872217732555257052566593902927190251647700772925906291999957600863362388167117384117837036701029399628843023219299985059376634255317458073562547555335984731301062004870297517096729003700261604439930220519609603599658755297242205026674299878994051 (-512366341021262236200477/137562500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1562590551421441066992546081345459669763629994230231971592953225139431512425074886211267694273921109200855918123277761038873148842641715941700363862534550832558729654546179175637446721589761899846690288185500431204208983305185786072774055855472909 (-14552190188322534614333373/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2769783408321111354047765599442600456963595865922651990434544450557211103264774202200134180994206050576994568608209914379637478991391483765139725962434955516810100746584020956958506626994654766182024841626103342690319618321330090554486433597964564 (-467945238078894840480687/124250000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2677293646205665045187961979610044064132292313775156336781981688671517992951263021877640341902731407033656284328589574074297760609169060226507868937884847298262222817453807689322369618476043059427648842062369366601856483538587669870224746142580993 (-29041038355567718973688521/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243226290023074949822558015355911706658757897413683716256940714486881821442720335722373785391559770173731395461481929622038267699233562350619613578929879444139794700162115690784712375676186749575661945624552092653912733747761937455064885569863937 (-7193993795685247402184043/1925875000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3148329400744290145172417995333206409961067083717524617186162895161393575276930884528482432966847253333077677339414139195557662069981396915294238215267502127378262640881143967456623151389295162467506950084796151924434154715336733214769744085618817 (-7148136716966995314055719/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1784161976964674328235181719498800873905600121441918260702165698610666897895388115236657545005778409034370032904128952049552433397981825328943578937146418752590600783636067673671190273935587641402799651037267927343211766202493113859398530191311111 (-145255470828684151133757/38517500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247042920831025935697077528313326625856707814701584472355757130189710410428225682668799499675778567376718933028406854717088652482556447808576739121216579106269727645903035173156676868070385923696885313752777590509881194463446340791933542549569665 (-28809838651707173374631397/7703500000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2348268574610867691357539566020135736643140083352566030559495077810272825396375836878182598413126390564797665358968742765921410167929257204544151565229351281303304191680960196683212697249816347350815660760887402396812533725559117029939661522129025 (-3601230220225061813695071/962937500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1114133970052185542356816963458633348576043974880318669611143268283910499570510664764857468684678055808180387184350276345154776858266300558001517399067145708957004004052558663387852848870530002159415959536927804340212340714067341624541571018305666 (-1034257584531293298956799/275125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1128905210883827862551178275743348873143001445978337176713535138339724134568032615951776521461293525459824577793328091914223668196951187986376773660456094791078795287237943551850268350890788988716871513620749045652717135501675422223462009997181191 (-2909956253827583672296629/770350000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3079336106580566129928265729767360793292234387968030707248831307449196548735791855255199370527433873863811664574032016352347231893077426064992846918884624886838314057641761018423460491207652392083243602682579615497811192970993938001403769079214209 (-5805228280450482324103479/1540700000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2658124901949400546879767651366043259855083004883227428586820859542116916737532852959486149808485137619317095848784628721373641496990701223172712358569850293378913518256819996519524369347323990609573684573899504368309464383828731133263012765311106 (-3616548320672350243239663/962937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2477555618092573287823604037161872388372057473230289601355115532559595791122076430601499082929436480584103757707835331729033116392811904699581339674116574179954901916773248786219094967431928286532113815021184976549061555241271410333800973417435393 (-28932239664648964031641251/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243449642459644867421534437867473417611442261360613373741301141327662852107211365819132001855384431346584507297893842202523043021444232173662226362145791099774800020438013799130112850529829290647135392157762598029450268124840633916807322783309953 (-28777956776090426679869859/7703500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1633743500853476092079128011635149736755068270039997903426566117301648957519562765299360404089928366273901614504724547155689246533058652238919950073253835581968273579480004531270074306049624814246819616274672070519876519227206788236388812796039298 (-28878595344402153071088771/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2815749131391786792304931134964649980947663193378409111292016683935257004721276008428777407649835645456246920023593421256942817875699832586557054941326262563317939418089073473792575788163032253596433584397019200928798811068432154784261330048397442 (-14374178704789414670607537/3851750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1591021818898260555667941453059262970194053800350776835711501486720940728575536317578868945162023013884513801621499714139673720887142804515782721129750045035730231497266580298273103221310616462712587208259180251515982838254113035654990067668627713 (-29074665666477598520298717/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792264905497811459273481398479010206385405521969663752256451361516851823187201081662412491533432907905795132576411083349580427013163862540737360344543633901344950468417964088789574540485277574430565608038527912723161358136643908661465449578422402 (-5805811531659956855383851/1540700000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 174933692361575012928958292904454213791627225559516834052619156940833384504451911874150235675570031769070783260884667118344745121055138290937442426026449258820315938843545659212176886686657610685957203160274230512169855247020318914358365579596044 (-1038234730451832284369889/275125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 195235321851213569165875228022672613145579411452936525625339801651401238219103164304982258824975569779894170982771728165785006952288203339633755396278511392359785218163156498843795674760585742439195664953285787544110101604857410026970586132742275 (-4155793259046870067255263/1100500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 11 835521726656058030651756975435546307805943314982322240537008318780521245408081590146016782238821759603877198460716564341304678736158880355709803350483433241439717900569 (-28868247740810081162947131/7703500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2108420928961983057717007569087638892908834091203528224510261426991951082714667732920483925921294614463132642815875117366133056361417180883088702138608725012788662468951823536851046565089545722070999187951261263391112122697878264665672727527518476 (-2906131636526503245298251/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2864500313304071667328923866451678626795704575317774366153624086571879217639416548726895755237745103704252403749170775875448736782385958339034051990372575265741917727987521293037563382283708042936639664655643201638119251996107903971903298870001944 (-3612601366077419290707003/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2755576786820958715532508658095049648061638229160572194337738604648661877516637263971807817852202697369267076206579095552005092594940386843592140306343512926867003139152196898002515031886955288987252469024932948362169893427935790414087606103122187 (-226759121953540159822719/60183593750000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1831700543986636614533943787912307392435857666199133386073624959925549976937867562403281810074391812450728700243910543986534448884476775162388072821048771114111908232820051573542408381059142658780280107137597480918145153986291826811764022803611918 (-3630725719620771659349759/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 15 27624977872827389846712124034351278314772444344439259075360582850774833394111369878047507600771011306501696733705035667544060288337182982593280566120731608365916134112690118081150245451825600618685332112223399677360252898252501262 (-904073302209002971955667/240734375000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2886265598008657838245404199375471978552371516853075273612221650367927392606432630427647228007351919093392362306346030070752514282687754430319057020153925399525643045951080079806926267870174001371259086946151244278744230497171655848700845589926158 (-14424446708216718727832643/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 613039171107177177639549489406045357041028429804605966827911299511063833887131689845515273235877282474755814228775814356762124477246401473401352589673873261950903051694849009044020495000754618798856074007261492695091115249615038837778650837369103 (-1792395164011435091373771/481468750000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2941622698469416885736222787501775174883681416964083746577691326821279297203401448398233723208456996391707933724759994450831134181892852314415709937492176484924524094694787514640724585541171279719636202883975690536417776533490107904841644528459904 (-517279949228917245882729/137562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 331312383592375942459559851799408238351430830296240589278789240189952478439057983782502422201248635425313735223833728400094331886343762632079878751175820484161787900489829060243286674414119730915098570089897529660596692407395750253403897505710350 (-14518876002156904742927553/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2617859237247720337091056100538854948377716194263633399592168441461226376979348723886019659919854376511839749555976009086647557295164246460547865003995682273361838903905076849070192330611898371177723550126604998073167266848190644908610829716914307 (-29037308403555050714396529/7703500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 423092887766386839272464479634747569470993327826945897939944287940214586261377670862103126489035243100422801354519045210477042910793112736680133191563042757446788657702445553242450752149524416548872024377937370821235944627446291021999196342927627 (-2907154790155560870547959/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1609191845664681489626230347638912485713988252034621192057831020228565417315014401088655644777577834717820596613643844479132890764633272247311796722263693932748276644225088990958990423749406353464478130194374884153379118142998369995613467348779275 (-1806533982918191963950641/481468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1037825473351622188681758506949239911145147515953289059256382883307885934828956906907712411563248273604728919614063067405101026801419108046873534143147849341513207537581576049615510183970739986515845579416169538458224691152045925611834923275997312 (-1815619544311441219527363/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1653480979856388755378318855617357001982822115561266484412926965821110290910855763414551804501049891108018464720646029764031320111274478686820748493859036753568203637331340156718122906599207967764153243783468639868051283724522182056569150616051979 (-907804993481820551801679/240734375000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 781118352288622467710220163752008514744022692814243804796452909348585007921941060516869098389663285578119136742833303930421679131744330267841884820067677275977243559381485640065530705996142447572491401556065873516815731827897085760864145164181771 (-7272085476668237562931851/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 76796747147832474335731549414744544053199543573377302800465397819203277980535578537614469545691769935193699296054957234764608570058901783304523991607893097918715570188986711164452662656804086871284211660267040782583054082798287797456176213467403 (-14450538745075992496841199/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1721708910988488056651956882885505441471914320492201447552268546191075337062968221889825536408698949554265478862106115022057889646628948285205035902009606388561532029244142206747277769697895512693995869398866314277892030599096219934838558627975449 (-14527670289956481940622553/3851750000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1815715099401856328892518269390736142869461975757453054215628430514106847505237405411141525354688257355603324857759991339477750081925169860465431893488639716377236707950081561307497364058189837860663514420670821207181920216641284943165313399427200 (-7258822560266707353944469/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 28887197515788071266280558693858260182424279282779994527148404796874668684727231337407497617143392548616710784017725521010376601808108892165814983800954480526119901514026813686068900794794047094612097 (-7240502044398776354009691/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1238379135073898199853061451184312867070384204910749181359068152522866058543557403407653613645437880347578949977968823282667232113836101958740897020017309953013853350449857517215610876695194460350009640060772647315314187896826007417782051095859470 (-14545625606499196834241643/3851750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1369685362722991666082731086246194366763934171669006664486175752288772463583743847290514113486556451887502247499823784112067924992775846231897023755533048138479678808561935939609953429739642647003197889428836346725243576637439608122921882690863375 (-7261689716032114324227171/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 30025512477340799930606039631952849595511309332089544660745674140677674486723313400580919832288566458003690282860799649481148787780735172352098950386682925575284218341594266699516326178266893002076289 (-3616618064317840641047637/962937500000000000000000:ℚ) true))))))))
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1699278309515702580094000277761125196009492709544194298546096272779391595790543650727272201422890493728305771912775440296877905728810073664437598247586158827356992189189721008020594429009560797208346189061012463409563103760051457183631889584976129 (-5804457490855922694247239/1540700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3216977052128621113716582429278751918500526267021526400983414539241656995679487304573150768458723737674143949353481266003378924562284262107400576998930556525555772638164753009782528341983364829386175647538372316297792866718971634196359590672310401 (-1427153748448099623430371/385175000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2073282394326697003858881746122103545353363385029379562374276488599500706969415255001640781742605144796115218474470789600356733842567111878173921338854497246602436278543402580183363915187693058322930163877985818615490615883805627712428496331313414 (-7266782880770288722216467/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250183946332882880983827165229444753119662832291258423786761293384621748132866260866363958415672978392740808360938887816985543740528644615186981643596822376855001674458988967270886982124807476774244001640927509759008468814390903145891625528025217 (-7209426884667438687339129/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3067985374824471263528161231653206524844888754420085111986706565440935318523782855650850569805634630804052198455412460723051398439092546440432973742560978045011100531992005785455822136707461307968505940428127972424616740151667304016582653513588993 (-14555507825017952367984681/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3248844821496854366712429521033571269034566168799832158849498028734868386548474087280537231430736866740605646810605862171854957671926185729006078016011289927192312093926732378213186765828790550289317957812519339557119209281314692307193841055498497 (-7206456573100501494294411/1925875000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 734864758532353666547665302485281821344620399634785675604033783034844377556096121230273511102726273282363072703545246553572807080805445551684849081072289015450429599175879178179441225028005764607382472423459873774150174854434421553730349816283393 (-1036525611247991584772709/275125000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2812538768958599738286982619704769041429295502340481066688175630226438382028276104399144881595316940073131291904880709701867464140553245901761501508843043305712672127504252598817346087716013462839412119442186026369459127078588267399250803941589121 (-7153468559936123815121409/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1273784312145705302806736905627329527864932842907768188350799069326217876599994816857585060066438100411740129510377626359751559559693871740721533054244700547494323293587020092886870243184493098837999347945701928109471157892428804868776884874408198 (-11661306078795609189249/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2618153281056050963821017671520392482826529890040977241546862342668094306212530334113061267762846200439326091068561187334588809241273732006150216669612226669916764437292805510410431212554076386414422743340535423273127226637514100535281482036949121 (-14465261526344203072503339/3851750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2896208076372846698756286498215575139991815692821289814765451347674332677596368957444405473103356932695608361751633178424265514601003240809092153530210931569252964825627875007261564967542036032592488053467560444848096610823276578609067437753729281 (-360674095828011669490599/96293750000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2486493596548152344152175212299915941489998027003814447286061425188646334213716562853106613891068153095784764570203352926828032696597333208016583582546204476433489287861182339148076310778606270530752720746401863162178853990428375200101752297189505 (-7188532120963658098349139/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1438582569756860050962946908639922068786828169459143619933987682316697906316826616552667945059235979142497771547408560021845308313025819472272537660585672599427162478318170059639734177439440162579222099475476099405545223497707090762939428613206278 (-5789436414257192658282441/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393801658151346744674962011678814307192600775706985111836071661781262327621829674762049259579557855972664004401568989078634497804098184799239037916753501937365650618165223433726030785013006237653185699619650042815596408280879388071011423673081985 (-1810920517924711667726757/481468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2925562342909992017159401758209901592437807438593862935206262772385908335872682422555532450883576296894662416947423150490314514700506804004467709357748135726972535738478037828848793039010376605603347715587928828702394716228947245102071875105034497 (-28860507483630674155388067/7703500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1387480730428465639417864514463632571149010794845900272604528896240288178059435070226299838453591783485360218651371254434614901036529717451199376159881530324574527674760794449546726022128109792539313257758178278299047779050177808582469331381207312 (-3622857667457732684343381/962937500000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 524689308265019563735163198314263870693242694271396847779996612819703670053149245405549526601748720699380908684148542757582773624016134740714906334914838844290297232474984903654729268741419677739945213042832260542173104891206070899351184668344448 (-29106116199229947707527101/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2378790733457159051399756857613320942257200207402693581972429695260456098184990515214882482181497588973819388719753730002819998217069438950473349586636162377784865553534280165552018097425745311366003145147208077389605490032460839967608927910277401 (-2905388199478019094038709/770350000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1891733459333794661824693589137408781358312790467332270989098114337336105707588325138877518053749695433843770117258862867901364996565670650988253039096770852455936293385665182542289791413459040633327566503851563693172683772912106143207957612675353 (-14456642430292578569598021/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106915613354379601205321998880942528576195011898695064158182937729644393812734514995181230319011445299851371348516269189311553087907877029997017727159521468230817166019205266552572981012156186101574718391368259851674371954823096365928413461381401 (-7230966208794218674447323/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 914976606180312438880506020515394904507665676248493618324759561736468570848566360485960772346764880153985519320002757555361769997851680285458742724697687039074909785907790854452997586307356056738408970286968696651190510219730818985252275088445710 (-29088999128154362298689757/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3259425866430717790376415541414005358432161093300399412544568893861812855667997657882067486176943167634683272651928171266505016425467417629233271275857729583350974476535422420425795780144403065092984988406014242930283369404027680279561957536194825 (-3614963403971178529025121/962937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1203600048091634934698973328935454417791433704901496694794775277709194349846202291547100156584850555926796657279481214620690951898314625430581691026922719422553569575359926221786689549463167840618459256774749327423697180290134814191967299689787659 (-3620584747190656797561609/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2576692400814208231137468104685375776487549004557363965096191787777410137958171608394685852440135743075823567976145715072540010015119878287628243072151019890487216790829420596801997994841890564715906966443099208148436248708613001792740708867817753 (-32323304820027011856111/8597656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1259985846060253068558349611268483226103850878404623444638341675791645160565778511993635285235011606417235334708276531322956500706315002487559035066288947065607813961581908613689567493331580026909806247387985230196651625446383140393927778557432078 (-14479544378752305856411143/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243703261430476461676309632787458855539234690157029788191704040768411547959263503865271473424237019413295697774515376581080483129495890159924898371489255376752760069778936862619124946920323847484519288067437465037529554059908703219311458625888521 (-899381465476583561130273/240734375000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1020136715736280194503493407899016077611407773238677046545942652360126493805234561074138999960094603470219826196293163756827630989130815191984677050127883911722870204069899277342422391991539782604974176551749669188454828182687324836458540357664899 (-7233118356861224817041427/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931040831383131940821192451614511524035786468401653340264585736177610786944526785144199967774873578803027469489171766058951671391783244521334606746020337619279828319635406276827540923191276490283646093291892443041829531236138761055827812645609603 (-14387560250970981727081497/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2303740511917625014776418707791291094270955179249773730610878977644907403513820693702842451660146199058364704998543186932037469799548508340774362056162380862700028029425462295614612774432137323630681365957679329870164555712263324349919946921820291 (-14223892884911881576429113/3851750000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 791986512547069465661405938454059880003166103649017094664012843371301320499917689070105971154490916253701051225765320757983166206039382961336294825987411569254791511555341677062775967190883539810567971192528140410675076799727550514516865816121624 (-7271689118835955834619799/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 824782334080316271875287809101434988237869311828116791918260897350218044054226183589856996581899207832816094495846000777831850101653879015396613709213280282989534976171416256819571869936433714952051143971659015039461709734289218114012845549236500 (-14388382001093381112690027/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1342768515930378277664764212664751680900920845876458095972408872135691790545076796592917821616400515671107574496526064504924207661207117387581379543061797609104929222163931146392073158600754157402566116347058034311638106242628989823952737437008003 (-2906552514036015184710819/770350000000000000000000:ℚ) true)))))))))
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1640644713462987670855450428195086809027322107578448884783284845652127867919431672326335695877113546563999803111644926977665935235326167396515935206665234083857652465939091733769235528189314857203260092518804502294882818829989721592523230486061186 (-3626700730766265024288147/962937500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3216669906713806769799620588731486888945011835258868370383284999408661315896493672506211780638464028111033588323337606661872626446375910748080765233406708788538625612298459871855054534575341959525773053511461687213805686125388554960338436258320514 (-2854034939876003708414283/770350000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1749257135397715699248561842976039605463433047838033857472119069805101755003703214822701898974251566764367295040477701281264124627827223180932033771900283629812007574609300501006970860112797207179056673976109906363586443129244749514908488128086303 (-3628467446516253135042579/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252469642702134856968645069351526045042651531476486436318318660186744446801832415135487715104086106639559268438087133956834963424083631163165583885788105890799186030839849923437783304382944209511108025093655250617078156782438352517159727369519392 (-3607248489068761507616901/962937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3062702405967639696510515270408054679302713045212200273993053826645192247928257137357489555775194675651154627202477904280771411303426751691745636851597014338264691877928335607012954692673386252331658803937246216430529759419556247780650477410664734 (-4158143392363841491275549/1100500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3249344427687624167226230717730294821853121721710559799576761131853706070376018167739667027956364822471151306666780800595777754029158761835422138339939877562553678411541747335780889764724119274816816925129986654113920732482255739128424084592476450 (-28830258638157792136687599/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2726179047955342856736702818505730956091358014664229282264050511063638031203006018249001815887987118171226436347930379643989240387001005434595187354495475795830496998600676907300257651233552492734941998469797731394276102517539162610516798855565590 (-2906714707432417563276093/770350000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 881298991832180157788187898528789372452848105500192785305141535784317634841729814382444293798321738853062194096734016406410469754761385089600367971198482507504328270538081616143199701377493584899232417643591024233579477548462544197222998559182978 (-727250683249279169533659/192587500000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2498342684242310914952946561689426627735042395843973434153070813862309682120587137650370510722371022143115935582619253086415211169081445332545343112333866341776630347697387737760818131520177941940129304661409306328249225781771943911039891508117790 (-1788583528209125089686753/481468750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1378684004481751244041409798296247849213211563481858438705608912667127650287300087283180121117396982020950241683453766638337045782205910220533481331939367763599636932202942720235592886290268047629042535759066443074002956596312018438902557448945951 (-8160398575636636884411/2170000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2787078101911628638310951383188014139520304392634613389594959034764034091052098001787063364521058222900389932503424056326415570178030316517066379687266471180613715263201388411847746139285531205181637949059691039718146297513553470065401677866311968 (-72018235948422640276137/19258750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2717152067135243943521340058910659839526505003808154382962161107572214437860040139840377293810720758626539472899160752191323894091226761873943337716000385231358088374083164671051568083276958722219679261293128440917597491931025211518357431257506082 (-2898240131343278873919183/770350000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2541831917171386945665456832836089772895658186232932614112964849942879356182879245879612819462426597210871337146767634354205038086381403797018009970441532757923656978742020932461425699077632887195726511078076621048752009621219934644247740017528962 (-5751338719979713397241219/1540700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1641515410285105722757098636300996485796340798810949228402672236808927999671685288678051592715022756457766008500751251476116045126875053085222519104510457272916636461965436747958120609260456374449689219132173804202724156278342256867879857064329503 (-7228516182378308819377491/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2289017067205061456181704455564371883688435967073837800873860172005786388591472633816984221862594891736157591024148094750321539888643013863062198915809982232764126993160346253549803844104846338604981719005399426535009128321029721816760196848230688 (-361711001452132328513481/96293750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2733764331123645749885842472798953850504002429869221713329574865960049730845183115330625759860814565296645238384923718689334467524502905560624076172730579577369144746740604769912594244177967102984696200234499490703949685303820231849605727810547841 (-7183390384297452483603549/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 990697770625224068049952732818909747459095175184010374989323341590429484060287991627626875470313975382784491966872795314138510523515128259718147465596571696336989339905022098936669384072084969779850514644979731193745460299902888496631425851277590 (-20734824132303305091693/5502500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 963873416485934728866503708445531429473431915325576213450442817439883175261681862813979835841028870135406853594822424370600235678535554863866542284133331334026345150405418077213618747473029670062407958799416900284814634444945318291595364839252098 (-14532049794521155789928949/3851750000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 886449225526707446829906901676028178644965374419597382479505023029396660543171112014097245088005910630366272581607688482619156736988974687780693708350791082869823542189768425697752947214772422628372716880523630271839088617540838262301820384264479 (-14553363936265415076994833/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2146426553521819322857998203448720896582347139514567092556484388282464219108613187555402428471761592085447363166165237335390467050294568228629992014260263841214935303183769331314038790773588331207144527762705129228933736355051898189170952844689696 (-14522522336749287097873473/3851750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1043238234067511834631982891291642696962331658578919820983388139901960910439992165503948020748915380333212449116211284527128958808576900223997543470860436554659161269148012777263201636332107890166337877184371203974543401318239006791380966631358751 (-7226404739531358570682461/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3139401215934909253825425154520325860193849560846286150235383130127095033716724947736397118171089523111592515834931869505265483128160924351511888937093525765364805052293418407185306072194704038941087556483756530587595681616331190082003696139976992 (-1445794053133317399611271/385175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1265126442390169893734701025080771124030441434903902222448164806022010661394990120315020171894507751890587513032684259094534216696266509350329808824093890312682682642600408161382743100507632776887469338321101658328876121546166261311169437679353986 (-14513562477872009539434291/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3249342265792320137680999738539016421120789845144294107895619811727722657327001484501689408586822083727981462370904188547123043989589838273342084295605175486488266628126539191117492413667989744784866674029532802964844372852778319621641194492891266 (-3603779943321550153364241/962937500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1179346734454848538243743770422796740704557817017492241872335964872301020110232514906134127886443225992105876462678745062255948720087794620644716837664358075793547916665412440455079841400818135468301191557023818176834273810678065977302333352657183 (-2069892919427309028900717/550250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2776659355407185304624297963218221311894791734731259778519873894303109327787556954574223701549223301437621667308871980192597333841854125124397212763845211779765615027115846319175421844644942137914504507996062852248270194262986833593887335299760416 (-14473811839576617222327993/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1003364888246253583769313169832831349710849751923863627694755797497686381453310907842591238786173095068189078748943962622733365706619081707632913448213181817628294506718184323475153021936266053317615056815619101532196332155430687383740244432982146 (-206470318292486582209473/55025000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236038899778509535072397663245409868216816901595312689094986389610175098359382389527389993510299331465600456559228536312961278510852498278512058635662544651412600024943017503467753528943393670301276006720930305142844725181491836778669150535184514 (-3589025432815203169971681/962937500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1226623607957250823690033581937126562472772454975390668612230133689507303938232902718588629108844869920889431761203763416147864933630547486169156870021391962080495066512279721604827874981180655596460211004298357034627986174966711146340533973385346 (-14466410748119024158565691/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709148548389797490719360858681043416961687209609867762273269908139915998046117464691926139994629320783808618255723466458936729926226197965494552288598319377419609044767483765819025702634589569817528052339340671219968711863190116919446012905828481 (-7176968944072173343304997/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2400977639839968395396387689931822562303381767436316671443441055853827715881756155349059457302303320932586128898021428531336514542526101004439361401008679640489584873572978497923678976312737699670349277330793309997306683239711630559963969989103745 (-1774267318159324516690083/481468750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 907863579924831959340104124470558312028767955641855645562260645660433942370406882538644220733466130461106173468402026982976323006757646295973743993690509252511873315777220964287876728315445760929883739890715751949349629346841767523572542159274270 (-14541941034380673760603671/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2221833487786580454059102980161629990897405757283635210526043602145766827649349803702977959850030980545226147742109552902699472512299142449528291368061401139216581045158885154980844564599347377191784038325563372930148299837063481913193008430698625 (-2068035795748119851665791/550250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1423799477571440477312404238339076928023249158240993683964652417597395107525027919604495550444283632255533270358910316248864509859349981025053356181586776651731580249832054736099972554988891293824639335078004276632002768163864840355653894298747170 (-7257906011385136101912441/1925875000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1946874552592632275867064421464314863039621531084518168121074425717237123064668411729077937572094828411118106037881584393036925419256279689136016726579195259061500888597360243179210701948618417917747666555327802805202977191566484460132941124608130 (-2880638050304614727740761/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1237072699136749779443394142562882020102454222437438549641850752595181525286776686500473334772918791490971811859982131975557538135213645392968606514794321207400392565769800169081510502902683596283499163467858877645665643369221509591160317689884802 (-14522257797145390553830869/3851750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 11 2336181958144797629841449746957461675729412609663703051728117669966816616892930913851066647798171930079369826519096907603431722684658429471080768396846436824815480946966 (-29093044330769420065726923/7703500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 11 2336181958144797629841449746957461675729412609660227840494079428186076129176703363295698068344058140684185147902729704711448848166777337030970055842680222471225973752086 (-7273261122710794790057301/1925875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 740513374211875129028551376242632785258953308193003943097312022774668934220968991927033822620377009202689102659509133830649656301699405222247537404351515151303524836912756747553899370990169103966968570798371789414652546583735358413952943733973122 (-5815299267915128488685871/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 802281119376563380626064293054676131341207619667887113011982150546224843757991566663423939694339864898226138388966143518226452183552521000677699379216173246930928309755789517636996707339793052631549447652477877658001926428646395348195962562101543 (-7276039196137960467128061/1925875000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (497/160:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤672) (j : Fin n) :
    Fin 672 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough544 : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough576 : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough608 : ∀ j : Fin 32,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 576 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough640 : ∀ j : Fin 32,((model.core.support (supportIndex 608 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 608 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough672 : ∀ j : Fin 32,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 640 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP249D80N128 (249/169:ℚ) := by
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
  by_cases h608 : j.val<608
  · let offset : Fin 32 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough608 offset
    rwa [atIndex] at valid
  by_cases h640 : j.val<640
  · let offset : Fin 32 := ⟨j.val-608,by omega⟩
    have atIndex : supportIndex 608 (by decide) offset=j := by
      apply Fin.ext
      change 608+(j.val-608)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h672 : j.val<672
  · let offset : Fin 32 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough672 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 672 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 537630465651082125139833847503845381928510152167070330387612500727308466852225547072772381869990601516769552145100559000246418122449020661855082705467789862389839248627782507047094281487696880370455988223416127002501115330174926655935607845273856 (-7276193685590831559483159/1925875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 706327792608000355275480795006140829790258769963099874747636875247219291648635286251761852502144174004097842155212235944211399361943023543331140289985170318324664741580944888805050576570882279780361854269674795941571755084940274891319795742474369 (-28958626700782069842693237/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 678161865221133418338204113560164561424443020878979232973099683886516080673665467697947439795606608689234492808262231062437179819846207183472399795067990234312371801094720967204611204990308023864863836426713937699534470106088329232865906936856836 (-28998031888446927740860749/7703500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 152357358307726231865681360154233068964931372977246581551399478820235660426393559969345683835671137908734670948839610819827184846021286591557705386467871594771349150417887175793837581397845013369924894402594138782541309649126882939727865689514246 (-726671987432340813137301/192587500000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 672 40 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 339216455153818656713077072562055434733868782363241451861136821524153842945849844610082368463527536934217185284732885560068614086701087816805668022012582913297815011130183377409969002130714621407500976309553154598822030469739877373425642453762304 (-29104949378074679165331081/7703500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 372955097462171402692452128231290588456524455220499315065957796349235408723912712527005053243763876247531502061208868864180075618678155306899789773279565282033566642847750527947255872431722659719383834024067071495446050260460905283387193387729154 (-14469816385409880551722689/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 458307765957543230286220953206338983184134487032314819410756355929969869792480514468739908096474369631050002354668528479070105009831706022351784834905700154323599510666209097739728951458721517400864459766495807087054551948738691056045698656583940 (-4137165069395990494399569/1100500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 301721897434559348767250600152342254972129290492499741214788781037177513886026935743122520217918983786352755894234075206775510669936689334264583185703505090145554723775341611982191526808013671272360226654100254401208167527613888995687670681846023 (-414931310184511094628423/110050000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 11 1160331239295065397306298572646781731946138905520906410518270200922632227385714072732926783021144560992195922060992270399571540266892711803568970658301494403951185445121 (-14549162562001729347435417/3851750000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 672 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3063711880840142203142995990145323138444852739166755724728194060158338070393669918428678622535203276267489823640162059492903876724462935979863542924067053028612962145558493117039370851436685651453995769209256394659052551375698381162786447889613067 (-7178532661488420187063803/1925875000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2903124865047322068722073879139001541630088644559431945537174206021749903126279907377531299475170214224283495394210811125835655515428220690907093404836771549182685474614238516608092331871597402232608256116843664355338858459059048771347406224543874 (-1452703164557283726982533/385175000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1582707716543057123527718754066144282860110893998613854297317780064325938502479782039474209571580807753628221702647255486325836308767282075604309826425098239664855288778776109540581032550215555305604427925396189401213423062154662322566839271915651 (-181784057169600231192837/48146875000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262684337546159205350752021853206401473046176240111682470752751786826553369168034912745293337568914241194941979674500843970160747991975258190041372732081542200606081974824141940325799960623710484078714863868114186493973551268912484257608019349774 (-7237154618128816959285399/1925875000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 672 40 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2191875427333151593740190660547365447942481451945775310402651525452162976099686063703071542334252843990336434867646045252235058036596962381072132074860750325542993697947026053578035664726770320798869899078247148058596016480745290943163190617272448 (-28837828763418463807415337/7703500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1122499306721409858976888046757062827667372350511540362976864946151828482639418690933103360785674557198205921106069151214515265547021281371375974807821448112299010287289957740251159322419541835782437157170505875551815885688149528708124046195769617 (-14456419539388855118645361/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1112155419097747631160990977827380351617454233818836187924181923329003962667685587814957367026169433716010909643620312073598864880578391237609323282227475377442979648331438406844262442969374445286867441716451872370857164712155965928144869270307085 (-1454368661733239287673991/385175000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3183005420019088969838635307905429871361517350338954443892645925356524405941707573561888266686618727889995080080759020045855865325025620180690652596944912942621117695803185977652016113473975213313771640717111646629388835841227448376597888511852815 (-7274581725868307556193989/1925875000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2642296494313900823454497632284223204932524102175194530145940760652935815895659300003074716843366178802197136649853603135145495895892830062008870293825610118533272924173289521084721661861119796048917048532783892379888514069668967126117442477117571 (-3617716980880252105445913/962937500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595618726280134039144745992595723488303125547642915319519643995329432250975795002912112642393986968512981718718069782892013426920674709763279898801020570715647661856506085666959152468995200410332406666304425081137532758662316510442708799386570883 (-14484462628142285774012247/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3245199970201344630252069104305052640949330666644270515283052207365078799390059874375124504838518028461257936820844424973246436233758968027447341808764626377468871513700150011475998093849432581980942728955017825694004661444703811741140702352584980 (-28793486996187755336750763/7703500000000000000000000:ℚ) true)))

private theorem packedTree8OK : packedTree8.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1530812070933973623888407594659424365934158707489770179332315034554295584939438859162168046437892258766830900435551428643784300502513578563559524918607444272746512696839275774711226676088521073115882002185412648401950339616557630727055884998389891 (-825249054384592868592873/220100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2872217732555257052566593902927190251647700772925906291999957600863362388167117384117837036701029399628843023219299985059376634255317458073562547555335984731301062004870297517096729003700261604439930220519609603599658755297242205026674299878994051 (-512366341021262236200477/137562500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1562590551421441066992546081345459669763629994230231971592953225139431512425074886211267694273921109200855918123277761038873148842641715941700363862534550832558729654546179175637446721589761899846690288185500431204208983305185786072774055855472909 (-14552190188322534614333373/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2769783408321111354047765599442600456963595865922651990434544450557211103264774202200134180994206050576994568608209914379637478991391483765139725962434955516810100746584020956958506626994654766182024841626103342690319618321330090554486433597964564 (-467945238078894840480687/124250000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree4 packedTree11

private theorem packedTree12OK : packedTree12.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 672 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2677293646205665045187961979610044064132292313775156336781981688671517992951263021877640341902731407033656284328589574074297760609169060226507868937884847298262222817453807689322369618476043059427648842062369366601856483538587669870224746142580993 (-29041038355567718973688521/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243226290023074949822558015355911706658757897413683716256940714486881821442720335722373785391559770173731395461481929622038267699233562350619613578929879444139794700162115690784712375676186749575661945624552092653912733747761937455064885569863937 (-7193993795685247402184043/1925875000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 672 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3148329400744290145172417995333206409961067083717524617186162895161393575276930884528482432966847253333077677339414139195557662069981396915294238215267502127378262640881143967456623151389295162467506950084796151924434154715336733214769744085618817 (-7148136716966995314055719/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1784161976964674328235181719498800873905600121441918260702165698610666897895388115236657545005778409034370032904128952049552433397981825328943578937146418752590600783636067673671190273935587641402799651037267927343211766202493113859398530191311111 (-145255470828684151133757/38517500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247042920831025935697077528313326625856707814701584472355757130189710410428225682668799499675778567376718933028406854717088652482556447808576739121216579106269727645903035173156676868070385923696885313752777590509881194463446340791933542549569665 (-28809838651707173374631397/7703500000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 672 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2348268574610867691357539566020135736643140083352566030559495077810272825396375836878182598413126390564797665358968742765921410167929257204544151565229351281303304191680960196683212697249816347350815660760887402396812533725559117029939661522129025 (-3601230220225061813695071/962937500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1114133970052185542356816963458633348576043974880318669611143268283910499570510664764857468684678055808180387184350276345154776858266300558001517399067145708957004004052558663387852848870530002159415959536927804340212340714067341624541571018305666 (-1034257584531293298956799/275125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1128905210883827862551178275743348873143001445978337176713535138339724134568032615951776521461293525459824577793328091914223668196951187986376773660456094791078795287237943551850268350890788988716871513620749045652717135501675422223462009997181191 (-2909956253827583672296629/770350000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3079336106580566129928265729767360793292234387968030707248831307449196548735791855255199370527433873863811664574032016352347231893077426064992846918884624886838314057641761018423460491207652392083243602682579615497811192970993938001403769079214209 (-5805228280450482324103479/1540700000000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2658124901949400546879767651366043259855083004883227428586820859542116916737532852959486149808485137619317095848784628721373641496990701223172712358569850293378913518256819996519524369347323990609573684573899504368309464383828731133263012765311106 (-3616548320672350243239663/962937500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2477555618092573287823604037161872388372057473230289601355115532559595791122076430601499082929436480584103757707835331729033116392811904699581339674116574179954901916773248786219094967431928286532113815021184976549061555241271410333800973417435393 (-28932239664648964031641251/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3243449642459644867421534437867473417611442261360613373741301141327662852107211365819132001855384431346584507297893842202523043021444232173662226362145791099774800020438013799130112850529829290647135392157762598029450268124840633916807322783309953 (-28777956776090426679869859/7703500000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1633743500853476092079128011635149736755068270039997903426566117301648957519562765299360404089928366273901614504724547155689246533058652238919950073253835581968273579480004531270074306049624814246819616274672070519876519227206788236388812796039298 (-28878595344402153071088771/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2815749131391786792304931134964649980947663193378409111292016683935257004721276008428777407649835645456246920023593421256942817875699832586557054941326262563317939418089073473792575788163032253596433584397019200928798811068432154784261330048397442 (-14374178704789414670607537/3851750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1591021818898260555667941453059262970194053800350776835711501486720940728575536317578868945162023013884513801621499714139673720887142804515782721129750045035730231497266580298273103221310616462712587208259180251515982838254113035654990067668627713 (-29074665666477598520298717/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2792264905497811459273481398479010206385405521969663752256451361516851823187201081662412491533432907905795132576411083349580427013163862540737360344543633901344950468417964088789574540485277574430565608038527912723161358136643908661465449578422402 (-5805811531659956855383851/1540700000000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree17 packedTree20

private theorem packedTree21OK : packedTree21.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 174933692361575012928958292904454213791627225559516834052619156940833384504451911874150235675570031769070783260884667118344745121055138290937442426026449258820315938843545659212176886686657610685957203160274230512169855247020318914358365579596044 (-1038234730451832284369889/275125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 195235321851213569165875228022672613145579411452936525625339801651401238219103164304982258824975569779894170982771728165785006952288203339633755396278511392359785218163156498843795674760585742439195664953285787544110101604857410026970586132742275 (-4155793259046870067255263/1100500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 11 835521726656058030651756975435546307805943314982322240537008318780521245408081590146016782238821759603877198460716564341304678736158880355709803350483433241439717900569 (-28868247740810081162947131/7703500000000000000000000:ℚ) true))

private theorem packedTree22OK : packedTree22.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2108420928961983057717007569087638892908834091203528224510261426991951082714667732920483925921294614463132642815875117366133056361417180883088702138608725012788662468951823536851046565089545722070999187951261263391112122697878264665672727527518476 (-2906131636526503245298251/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2864500313304071667328923866451678626795704575317774366153624086571879217639416548726895755237745103704252403749170775875448736782385958339034051990372575265741917727987521293037563382283708042936639664655643201638119251996107903971903298870001944 (-3612601366077419290707003/962937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2755576786820958715532508658095049648061638229160572194337738604648661877516637263971807817852202697369267076206579095552005092594940386843592140306343512926867003139152196898002515031886955288987252469024932948362169893427935790414087606103122187 (-226759121953540159822719/60183593750000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1831700543986636614533943787912307392435857666199133386073624959925549976937867562403281810074391812450728700243910543986534448884476775162388072821048771114111908232820051573542408381059142658780280107137597480918145153986291826811764022803611918 (-3630725719620771659349759/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 15 27624977872827389846712124034351278314772444344439259075360582850774833394111369878047507600771011306501696733705035667544060288337182982593280566120731608365916134112690118081150245451825600618685332112223399677360252898252501262 (-904073302209002971955667/240734375000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2886265598008657838245404199375471978552371516853075273612221650367927392606432630427647228007351919093392362306346030070752514282687754430319057020153925399525643045951080079806926267870174001371259086946151244278744230497171655848700845589926158 (-14424446708216718727832643/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 613039171107177177639549489406045357041028429804605966827911299511063833887131689845515273235877282474755814228775814356762124477246401473401352589673873261950903051694849009044020495000754618798856074007261492695091115249615038837778650837369103 (-1792395164011435091373771/481468750000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2941622698469416885736222787501775174883681416964083746577691326821279297203401448398233723208456996391707933724759994450831134181892852314415709937492176484924524094694787514640724585541171279719636202883975690536417776533490107904841644528459904 (-517279949228917245882729/137562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 331312383592375942459559851799408238351430830296240589278789240189952478439057983782502422201248635425313735223833728400094331886343762632079878751175820484161787900489829060243286674414119730915098570089897529660596692407395750253403897505710350 (-14518876002156904742927553/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2617859237247720337091056100538854948377716194263633399592168441461226376979348723886019659919854376511839749555976009086647557295164246460547865003995682273361838903905076849070192330611898371177723550126604998073167266848190644908610829716914307 (-29037308403555050714396529/7703500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 423092887766386839272464479634747569470993327826945897939944287940214586261377670862103126489035243100422801354519045210477042910793112736680133191563042757446788657702445553242450752149524416548872024377937370821235944627446291021999196342927627 (-2907154790155560870547959/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1609191845664681489626230347638912485713988252034621192057831020228565417315014401088655644777577834717820596613643844479132890764633272247311796722263693932748276644225088990958990423749406353464478130194374884153379118142998369995613467348779275 (-1806533982918191963950641/481468750000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1037825473351622188681758506949239911145147515953289059256382883307885934828956906907712411563248273604728919614063067405101026801419108046873534143147849341513207537581576049615510183970739986515845579416169538458224691152045925611834923275997312 (-1815619544311441219527363/481468750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1653480979856388755378318855617357001982822115561266484412926965821110290910855763414551804501049891108018464720646029764031320111274478686820748493859036753568203637331340156718122906599207967764153243783468639868051283724522182056569150616051979 (-907804993481820551801679/240734375000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 781118352288622467710220163752008514744022692814243804796452909348585007921941060516869098389663285578119136742833303930421679131744330267841884820067677275977243559381485640065530705996142447572491401556065873516815731827897085760864145164181771 (-7272085476668237562931851/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 76796747147832474335731549414744544053199543573377302800465397819203277980535578537614469545691769935193699296054957234764608570058901783304523991607893097918715570188986711164452662656804086871284211660267040782583054082798287797456176213467403 (-14450538745075992496841199/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1721708910988488056651956882885505441471914320492201447552268546191075337062968221889825536408698949554265478862106115022057889646628948285205035902009606388561532029244142206747277769697895512693995869398866314277892030599096219934838558627975449 (-14527670289956481940622553/3851750000000000000000000:ℚ) true)))

private theorem packedTree30OK : packedTree30.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1815715099401856328892518269390736142869461975757453054215628430514106847505237405411141525354688257355603324857759991339477750081925169860465431893488639716377236707950081561307497364058189837860663514420670821207181920216641284943165313399427200 (-7258822560266707353944469/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 28887197515788071266280558693858260182424279282779994527148404796874668684727231337407497617143392548616710784017725521010376601808108892165814983800954480526119901514026813686068900794794047094612097 (-7240502044398776354009691/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1238379135073898199853061451184312867070384204910749181359068152522866058543557403407653613645437880347578949977968823282667232113836101958740897020017309953013853350449857517215610876695194460350009640060772647315314187896826007417782051095859470 (-14545625606499196834241643/3851750000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 672 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1369685362722991666082731086246194366763934171669006664486175752288772463583743847290514113486556451887502247499823784112067924992775846231897023755533048138479678808561935939609953429739642647003197889428836346725243576637439608122921882690863375 (-7261689716032114324227171/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 30025512477340799930606039631952849595511309332089544660745674140677674486723313400580919832288566458003690282860799649481148787780735172352098950386682925575284218341594266699516326178266893002076289 (-3616618064317840641047637/962937500000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree28 packedTree35

private theorem packedTree36OK : packedTree36.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree21 packedTree36

private theorem packedTree37OK : packedTree37.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree12 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 1699278309515702580094000277761125196009492709544194298546096272779391595790543650727272201422890493728305771912775440296877905728810073664437598247586158827356992189189721008020594429009560797208346189061012463409563103760051457183631889584976129 (-5804457490855922694247239/1540700000000000000000000:ℚ) true)

private theorem packedTree39OK : packedTree39.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3216977052128621113716582429278751918500526267021526400983414539241656995679487304573150768458723737674143949353481266003378924562284262107400576998930556525555772638164753009782528341983364829386175647538372316297792866718971634196359590672310401 (-1427153748448099623430371/385175000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2073282394326697003858881746122103545353363385029379562374276488599500706969415255001640781742605144796115218474470789600356733842567111878173921338854497246602436278543402580183363915187693058322930163877985818615490615883805627712428496331313414 (-7266782880770288722216467/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3250183946332882880983827165229444753119662832291258423786761293384621748132866260866363958415672978392740808360938887816985543740528644615186981643596822376855001674458988967270886982124807476774244001640927509759008468814390903145891625528025217 (-7209426884667438687339129/1925875000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3067985374824471263528161231653206524844888754420085111986706565440935318523782855650850569805634630804052198455412460723051398439092546440432973742560978045011100531992005785455822136707461307968505940428127972424616740151667304016582653513588993 (-14555507825017952367984681/3851750000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 3248844821496854366712429521033571269034566168799832158849498028734868386548474087280537231430736866740605646810605862171854957671926185729006078016011289927192312093926732378213186765828790550289317957812519339557119209281314692307193841055498497 (-7206456573100501494294411/1925875000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 734864758532353666547665302485281821344620399634785675604033783034844377556096121230273511102726273282363072703545246553572807080805445551684849081072289015450429599175879178179441225028005764607382472423459873774150174854434421553730349816283393 (-1036525611247991584772709/275125000000000000000000:ℚ) true)

private theorem packedTree44OK : packedTree44.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2812538768958599738286982619704769041429295502340481066688175630226438382028276104399144881595316940073131291904880709701867464140553245901761501508843043305712672127504252598817346087716013462839412119442186026369459127078588267399250803941589121 (-7153468559936123815121409/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1273784312145705302806736905627329527864932842907768188350799069326217876599994816857585060066438100411740129510377626359751559559693871740721533054244700547494323293587020092886870243184493098837999347945701928109471157892428804868776884874408198 (-11661306078795609189249/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2618153281056050963821017671520392482826529890040977241546862342668094306212530334113061267762846200439326091068561187334588809241273732006150216669612226669916764437292805510410431212554076386414422743340535423273127226637514100535281482036949121 (-14465261526344203072503339/3851750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2896208076372846698756286498215575139991815692821289814765451347674332677596368957444405473103356932695608361751633178424265514601003240809092153530210931569252964825627875007261564967542036032592488053467560444848096610823276578609067437753729281 (-360674095828011669490599/96293750000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2486493596548152344152175212299915941489998027003814447286061425188646334213716562853106613891068153095784764570203352926828032696597333208016583582546204476433489287861182339148076310778606270530752720746401863162178853990428375200101752297189505 (-7188532120963658098349139/1925875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1438582569756860050962946908639922068786828169459143619933987682316697906316826616552667945059235979142497771547408560021845308313025819472272537660585672599427162478318170059639734177439440162579222099475476099405545223497707090762939428613206278 (-5789436414257192658282441/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2393801658151346744674962011678814307192600775706985111836071661781262327621829674762049259579557855972664004401568989078634497804098184799239037916753501937365650618165223433726030785013006237653185699619650042815596408280879388071011423673081985 (-1810920517924711667726757/481468750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2925562342909992017159401758209901592437807438593862935206262772385908335872682422555532450883576296894662416947423150490314514700506804004467709357748135726972535738478037828848793039010376605603347715587928828702394716228947245102071875105034497 (-28860507483630674155388067/7703500000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree43 packedTree48

private theorem packedTree49OK : packedTree49.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 1387480730428465639417864514463632571149010794845900272604528896240288178059435070226299838453591783485360218651371254434614901036529717451199376159881530324574527674760794449546726022128109792539313257758178278299047779050177808582469331381207312 (-3622857667457732684343381/962937500000000000000000:ℚ) true)

private theorem packedTree50OK : packedTree50.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 524689308265019563735163198314263870693242694271396847779996612819703670053149245405549526601748720699380908684148542757582773624016134740714906334914838844290297232474984903654729268741419677739945213042832260542173104891206070899351184668344448 (-29106116199229947707527101/7703500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2378790733457159051399756857613320942257200207402693581972429695260456098184990515214882482181497588973819388719753730002819998217069438950473349586636162377784865553534280165552018097425745311366003145147208077389605490032460839967608927910277401 (-2905388199478019094038709/770350000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1891733459333794661824693589137408781358312790467332270989098114337336105707588325138877518053749695433843770117258862867901364996565670650988253039096770852455936293385665182542289791413459040633327566503851563693172683772912106143207957612675353 (-14456642430292578569598021/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3106915613354379601205321998880942528576195011898695064158182937729644393812734514995181230319011445299851371348516269189311553087907877029997017727159521468230817166019205266552572981012156186101574718391368259851674371954823096365928413461381401 (-7230966208794218674447323/1925875000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 914976606180312438880506020515394904507665676248493618324759561736468570848566360485960772346764880153985519320002757555361769997851680285458742724697687039074909785907790854452997586307356056738408970286968696651190510219730818985252275088445710 (-29088999128154362298689757/7703500000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 3259425866430717790376415541414005358432161093300399412544568893861812855667997657882067486176943167634683272651928171266505016425467417629233271275857729583350974476535422420425795780144403065092984988406014242930283369404027680279561957536194825 (-3614963403971178529025121/962937500000000000000000:ℚ) true)

private theorem packedTree54OK : packedTree54.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree53 packedTree54

private theorem packedTree55OK : packedTree55.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1203600048091634934698973328935454417791433704901496694794775277709194349846202291547100156584850555926796657279481214620690951898314625430581691026922719422553569575359926221786689549463167840618459256774749327423697180290134814191967299689787659 (-3620584747190656797561609/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2576692400814208231137468104685375776487549004557363965096191787777410137958171608394685852440135743075823567976145715072540010015119878287628243072151019890487216790829420596801997994841890564715906966443099208148436248708613001792740708867817753 (-32323304820027011856111/8597656250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1259985846060253068558349611268483226103850878404623444638341675791645160565778511993635285235011606417235334708276531322956500706315002487559035066288947065607813961581908613689567493331580026909806247387985230196651625446383140393927778557432078 (-14479544378752305856411143/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243703261430476461676309632787458855539234690157029788191704040768411547959263503865271473424237019413295697774515376581080483129495890159924898371489255376752760069778936862619124946920323847484519288067437465037529554059908703219311458625888521 (-899381465476583561130273/240734375000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1020136715736280194503493407899016077611407773238677046545942652360126493805234561074138999960094603470219826196293163756827630989130815191984677050127883911722870204069899277342422391991539782604974176551749669188454828182687324836458540357664899 (-7233118356861224817041427/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931040831383131940821192451614511524035786468401653340264585736177610786944526785144199967774873578803027469489171766058951671391783244521334606746020337619279828319635406276827540923191276490283646093291892443041829531236138761055827812645609603 (-14387560250970981727081497/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2303740511917625014776418707791291094270955179249773730610878977644907403513820693702842451660146199058364704998543186932037469799548508340774362056162380862700028029425462295614612774432137323630681365957679329870164555712263324349919946921820291 (-14223892884911881576429113/3851750000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 672 40 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 791986512547069465661405938454059880003166103649017094664012843371301320499917689070105971154490916253701051225765320757983166206039382961336294825987411569254791511555341677062775967190883539810567971192528140410675076799727550514516865816121624 (-7271689118835955834619799/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 824782334080316271875287809101434988237869311828116791918260897350218044054226183589856996581899207832816094495846000777831850101653879015396613709213280282989534976171416256819571869936433714952051143971659015039461709734289218114012845549236500 (-14388382001093381112690027/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1342768515930378277664764212664751680900920845876458095972408872135691790545076796592917821616400515671107574496526064504924207661207117387581379543061797609104929222163931146392073158600754157402566116347058034311638106242628989823952737437008003 (-2906552514036015184710819/770350000000000000000000:ℚ) true))

private theorem packedTree58OK : packedTree58.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 672 40 4 :=
  .split 0 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree56 packedTree59

private theorem packedTree60OK : packedTree60.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree55 packedTree60

private theorem packedTree61OK : packedTree61.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree50 packedTree61

private theorem packedTree62OK : packedTree62.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree49 packedTree62

private theorem packedTree63OK : packedTree63.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree38 packedTree63

private theorem packedTree64OK : packedTree64.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 1640644713462987670855450428195086809027322107578448884783284845652127867919431672326335695877113546563999803111644926977665935235326167396515935206665234083857652465939091733769235528189314857203260092518804502294882818829989721592523230486061186 (-3626700730766265024288147/962937500000000000000000:ℚ) true)

private theorem packedTree65OK : packedTree65.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3216669906713806769799620588731486888945011835258868370383284999408661315896493672506211780638464028111033588323337606661872626446375910748080765233406708788538625612298459871855054534575341959525773053511461687213805686125388554960338436258320514 (-2854034939876003708414283/770350000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1749257135397715699248561842976039605463433047838033857472119069805101755003703214822701898974251566764367295040477701281264124627827223180932033771900283629812007574609300501006970860112797207179056673976109906363586443129244749514908488128086303 (-3628467446516253135042579/962937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3252469642702134856968645069351526045042651531476486436318318660186744446801832415135487715104086106639559268438087133956834963424083631163165583885788105890799186030839849923437783304382944209511108025093655250617078156782438352517159727369519392 (-3607248489068761507616901/962937500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3062702405967639696510515270408054679302713045212200273993053826645192247928257137357489555775194675651154627202477904280771411303426751691745636851597014338264691877928335607012954692673386252331658803937246216430529759419556247780650477410664734 (-4158143392363841491275549/1100500000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 3249344427687624167226230717730294821853121721710559799576761131853706070376018167739667027956364822471151306666780800595777754029158761835422138339939877562553678411541747335780889764724119274816816925129986654113920732482255739128424084592476450 (-28830258638157792136687599/7703500000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 672 40 4 :=
  .split 0 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 2726179047955342856736702818505730956091358014664229282264050511063638031203006018249001815887987118171226436347930379643989240387001005434595187354495475795830496998600676907300257651233552492734941998469797731394276102517539162610516798855565590 (-2906714707432417563276093/770350000000000000000000:ℚ) true)

private theorem packedTree69OK : packedTree69.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree65 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 881298991832180157788187898528789372452848105500192785305141535784317634841729814382444293798321738853062194096734016406410469754761385089600367971198482507504328270538081616143199701377493584899232417643591024233579477548462544197222998559182978 (-727250683249279169533659/192587500000000000000000:ℚ) true)

private theorem packedTree72OK : packedTree72.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2498342684242310914952946561689426627735042395843973434153070813862309682120587137650370510722371022143115935582619253086415211169081445332545343112333866341776630347697387737760818131520177941940129304661409306328249225781771943911039891508117790 (-1788583528209125089686753/481468750000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1378684004481751244041409798296247849213211563481858438705608912667127650287300087283180121117396982020950241683453766638337045782205910220533481331939367763599636932202942720235592886290268047629042535759066443074002956596312018438902557448945951 (-8160398575636636884411/2170000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2787078101911628638310951383188014139520304392634613389594959034764034091052098001787063364521058222900389932503424056326415570178030316517066379687266471180613715263201388411847746139285531205181637949059691039718146297513553470065401677866311968 (-72018235948422640276137/19258750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2717152067135243943521340058910659839526505003808154382962161107572214437860040139840377293810720758626539472899160752191323894091226761873943337716000385231358088374083164671051568083276958722219679261293128440917597491931025211518357431257506082 (-2898240131343278873919183/770350000000000000000000:ℚ) true))

private theorem packedTree73OK : packedTree73.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2541831917171386945665456832836089772895658186232932614112964849942879356182879245879612819462426597210871337146767634354205038086381403797018009970441532757923656978742020932461425699077632887195726511078076621048752009621219934644247740017528962 (-5751338719979713397241219/1540700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1641515410285105722757098636300996485796340798810949228402672236808927999671685288678051592715022756457766008500751251476116045126875053085222519104510457272916636461965436747958120609260456374449689219132173804202724156278342256867879857064329503 (-7228516182378308819377491/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2289017067205061456181704455564371883688435967073837800873860172005786388591472633816984221862594891736157591024148094750321539888643013863062198915809982232764126993160346253549803844104846338604981719005399426535009128321029721816760196848230688 (-361711001452132328513481/96293750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2733764331123645749885842472798953850504002429869221713329574865960049730845183115330625759860814565296645238384923718689334467524502905560624076172730579577369144746740604769912594244177967102984696200234499490703949685303820231849605727810547841 (-7183390384297452483603549/1925875000000000000000000:ℚ) true))

private theorem packedTree74OK : packedTree74.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 990697770625224068049952732818909747459095175184010374989323341590429484060287991627626875470313975382784491966872795314138510523515128259718147465596571696336989339905022098936669384072084969779850514644979731193745460299902888496631425851277590 (-20734824132303305091693/5502500000000000000000:ℚ) true)

private theorem packedTree76OK : packedTree76.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree72 packedTree77

private theorem packedTree78OK : packedTree78.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 963873416485934728866503708445531429473431915325576213450442817439883175261681862813979835841028870135406853594822424370600235678535554863866542284133331334026345150405418077213618747473029670062407958799416900284814634444945318291595364839252098 (-14532049794521155789928949/3851750000000000000000000:ℚ) true)

private theorem packedTree80OK : packedTree80.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree81 : ClippedChartTree 672 40 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 886449225526707446829906901676028178644965374419597382479505023029396660543171112014097245088005910630366272581607688482619156736988974687780693708350791082869823542189768425697752947214772422628372716880523630271839088617540838262301820384264479 (-14553363936265415076994833/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2146426553521819322857998203448720896582347139514567092556484388282464219108613187555402428471761592085447363166165237335390467050294568228629992014260263841214935303183769331314038790773588331207144527762705129228933736355051898189170952844689696 (-14522522336749287097873473/3851750000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1043238234067511834631982891291642696962331658578919820983388139901960910439992165503948020748915380333212449116211284527128958808576900223997543470860436554659161269148012777263201636332107890166337877184371203974543401318239006791380966631358751 (-7226404739531358570682461/1925875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3139401215934909253825425154520325860193849560846286150235383130127095033716724947736397118171089523111592515834931869505265483128160924351511888937093525765364805052293418407185306072194704038941087556483756530587595681616331190082003696139976992 (-1445794053133317399611271/385175000000000000000000:ℚ) true)))

private theorem packedTree81OK : packedTree81.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 1265126442390169893734701025080771124030441434903902222448164806022010661394990120315020171894507751890587513032684259094534216696266509350329808824093890312682682642600408161382743100507632776887469338321101658328876121546166261311169437679353986 (-14513562477872009539434291/3851750000000000000000000:ℚ) true)

private theorem packedTree82OK : packedTree82.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 672 40 4 :=
  .leaf (decodeClippedLeaf 16 3249342265792320137680999738539016421120789845144294107895619811727722657327001484501689408586822083727981462370904188547123043989589838273342084295605175486488266628126539191117492413667989744784866674029532802964844372852778319621641194492891266 (-3603779943321550153364241/962937500000000000000000:ℚ) true)

private theorem packedTree84OK : packedTree84.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 672 40 4 :=
  .split 0 true packedTree83 packedTree84

private theorem packedTree85OK : packedTree85.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1179346734454848538243743770422796740704557817017492241872335964872301020110232514906134127886443225992105876462678745062255948720087794620644716837664358075793547916665412440455079841400818135468301191557023818176834273810678065977302333352657183 (-2069892919427309028900717/550250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2776659355407185304624297963218221311894791734731259778519873894303109327787556954574223701549223301437621667308871980192597333841854125124397212763845211779765615027115846319175421844644942137914504507996062852248270194262986833593887335299760416 (-14473811839576617222327993/3851750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1003364888246253583769313169832831349710849751923863627694755797497686381453310907842591238786173095068189078748943962622733365706619081707632913448213181817628294506718184323475153021936266053317615056815619101532196332155430687383740244432982146 (-206470318292486582209473/55025000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3236038899778509535072397663245409868216816901595312689094986389610175098359382389527389993510299331465600456559228536312961278510852498278512058635662544651412600024943017503467753528943393670301276006720930305142844725181491836778669150535184514 (-3589025432815203169971681/962937500000000000000000:ℚ) true))

private theorem packedTree86OK : packedTree86.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1226623607957250823690033581937126562472772454975390668612230133689507303938232902718588629108844869920889431761203763416147864933630547486169156870021391962080495066512279721604827874981180655596460211004298357034627986174966711146340533973385346 (-14466410748119024158565691/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2709148548389797490719360858681043416961687209609867762273269908139915998046117464691926139994629320783808618255723466458936729926226197965494552288598319377419609044767483765819025702634589569817528052339340671219968711863190116919446012905828481 (-7176968944072173343304997/1925875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2400977639839968395396387689931822562303381767436316671443441055853827715881756155349059457302303320932586128898021428531336514542526101004439361401008679640489584873572978497923678976312737699670349277330793309997306683239711630559963969989103745 (-1774267318159324516690083/481468750000000000000000:ℚ) true))

private theorem packedTree87OK : packedTree87.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 672 40 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 907863579924831959340104124470558312028767955641855645562260645660433942370406882538644220733466130461106173468402026982976323006757646295973743993690509252511873315777220964287876728315445760929883739890715751949349629346841767523572542159274270 (-14541941034380673760603671/3851750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2221833487786580454059102980161629990897405757283635210526043602145766827649349803702977959850030980545226147742109552902699472512299142449528291368061401139216581045158885154980844564599347377191784038325563372930148299837063481913193008430698625 (-2068035795748119851665791/550250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1423799477571440477312404238339076928023249158240993683964652417597395107525027919604495550444283632255533270358910316248864509859349981025053356181586776651731580249832054736099972554988891293824639335078004276632002768163864840355653894298747170 (-7257906011385136101912441/1925875000000000000000000:ℚ) true))

private theorem packedTree88OK : packedTree88.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree87 packedTree88

private theorem packedTree89OK : packedTree89.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree88OK⟩

private def packedTree90 : ClippedChartTree 672 40 4 :=
  .split 2 true packedTree86 packedTree89

private theorem packedTree90OK : packedTree90.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 672 40 4 :=
  .split 2 false packedTree85 packedTree90

private theorem packedTree91OK : packedTree91.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree90OK⟩

private def packedTree92 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree80 packedTree91

private theorem packedTree92OK : packedTree92.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 672 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1946874552592632275867064421464314863039621531084518168121074425717237123064668411729077937572094828411118106037881584393036925419256279689136016726579195259061500888597360243179210701948618417917747666555327802805202977191566484460132941124608130 (-2880638050304614727740761/770350000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1237072699136749779443394142562882020102454222437438549641850752595181525286776686500473334772918791490971811859982131975557538135213645392968606514794321207400392565769800169081510502902683596283499163467858877645665643369221509591160317689884802 (-14522257797145390553830869/3851750000000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 672 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 11 2336181958144797629841449746957461675729412609663703051728117669966816616892930913851066647798171930079369826519096907603431722684658429471080768396846436824815480946966 (-29093044330769420065726923/7703500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 11 2336181958144797629841449746957461675729412609660227840494079428186076129176703363295698068344058140684185147902729704711448848166777337030970055842680222471225973752086 (-7273261122710794790057301/1925875000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 740513374211875129028551376242632785258953308193003943097312022774668934220968991927033822620377009202689102659509133830649656301699405222247537404351515151303524836912756747553899370990169103966968570798371789414652546583735358413952943733973122 (-5815299267915128488685871/1540700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 802281119376563380626064293054676131341207619667887113011982150546224843757991566663423939694339864898226138388966143518226452183552521000677699379216173246930928309755789517636996707339793052631549447652477877658001926428646395348195962562101543 (-7276039196137960467128061/1925875000000000000000000:ℚ) true))))

private theorem packedTree94OK : packedTree94.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 672 40 4 :=
  .split 0 false packedTree93 packedTree94

private theorem packedTree95OK : packedTree95.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree94OK⟩

private def packedTree96 : ClippedChartTree 672 40 4 :=
  .split 1 true packedTree92 packedTree95

private theorem packedTree96OK : packedTree96.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 672 40 4 :=
  .split 1 false packedTree79 packedTree96

private theorem packedTree97OK : packedTree97.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree79OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 672 40 4 :=
  .split 0 true packedTree64 packedTree97

private theorem packedTree98OK : packedTree98.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree97OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree98 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree98OK

private theorem numeric310Collision39S1Grouped4Support16Fast (p : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(497/160 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (497/160:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision39S1Grouped4Support16Fast (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((18513794583/7703500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((1740731983/1540700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(1562503784859/1250000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)=(1562503784859/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7121482448499/5000000000000 : ℝ) := by
    change (1:ℝ)+(((312503784859/1250000000000:ℚ):ℚ):ℝ)+(((871467309063/5000000000000:ℚ):ℚ):ℝ)=(7121482448499/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (497/160 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1562503784859/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(497/160:ℚ)) ⟨1562503784859, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7121482448499/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(497/160:ℚ)) ⟨7121482448499, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision39S1Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (497/160 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(1740731983/1540700000:ℚ),(18513794583/7703500000:ℚ),(877/1250:ℚ),(312503784859/1250000000000:ℚ),(871467309063/5000000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,false,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision39S1Grouped4Support16Fast

#print axioms solution
