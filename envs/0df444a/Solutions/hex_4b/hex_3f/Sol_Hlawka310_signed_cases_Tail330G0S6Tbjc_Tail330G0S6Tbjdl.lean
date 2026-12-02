-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S6Tbjc_Tail330G0S6Tbjdl
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:00:52.806151+00:00
-- url     : https://prove2.me/submissions/50983318-3d60-487b-baea-e716fbf05a2c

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

private def supportWords_packet0 : Array ℕ := #[988900613063887922606171621003940255969424544461097347448457368040529808669329026981973117067387535259716258214773332534432068435107629653136846591369942795833517914855087589770547657463845830864031613792726757713133291676843925653060432168860821787740340801433589800400070823035224252103397192476886234275844222385092439903254699239386917653564135605527081537327707203097041977950893949135423279940152607262247433,
  1006240001038931200306866192720208333320325014529606339045893630414252889285408300032036447602361197231853979395289193015469990291721448852113425307013064808857524004269880905862867288471619283225645285282767216165689045204206649130161043816841287535402933818398157999196244557453247825519678207640198064871309273327991934416875777175237709416769403129658049048056464566165205527793814856953563165559467912775425476,
  1057726371600665352899772637451314586570846260590395094382478809901118082332878047107365260497275213063368622472394055233806565061257159699490389634773981609294931240233095158414031726186949874530460409889632240796862371555937922093252515097819073695013060678431642247474818131726093625745594628100400339111493113401525106926826652011463046958488526238867819091560966794900662050423557263700025331702523700642133347,
  970421661395953247258880446399148949531377734142516270019472863909822190309213452309233600313767185456385388921338731139232929404121187062206950259243202457235906358600879237445464309043869577097691142636579267864167736254900256974189587516471528005160936266856119545227092542736729418167808715699807009752590137870803732518454583207133985156126592848469677124226268503647461680667954247388108189826566651668619749,
  633163611454453365214802005823969933495433297597507688340022829596078431674206197664750099729172928807279457585429237327322060584874966977189077095540886876889480876939336937962579779336687771277705175357232650099566614388039435673788005042065335022913346696623117997889640870811255702652298107714836652310948380542477430431606047899129385296141444885362700323243105475470524223250646208576263876835580320676119102,
  537241179945932492393574554285780651709006907913555645481052917270994336391158186058442604993566471469999281521987974809271740358241702771393152448499790747554421884167704484394956213595616795301391861580440193357505812798001079946601736118637776495441463175952790482509104087115503111937271655452562677963796564687375763769586034772390929397794704341852326451666995561683364255951944968664688103652518686016111311,
  607428591806790036331858486195044217120201026679342658917264368644767182636946866385397352340327277812814620001784639891284402050337387125246929777343270182875831995143297412910910116789099202139068323792342421778713416155412385469573583733490816811140742350695676357854392180166931333536472721603938630909585523092619289282653505730463007926730068639389547067395582949176195868235631847036900138831055245631612570,
  822317927376801873202361909561060511788774968404241499837568827745100210414720155663387951694412485686454917724837677588704011565414344225564610127167943362680186524219714993942294045513143555324906457207874086042298029029214270479778518235651045464115252438383679903540534084339886766579936976097783125445994615822541940000092014539803214165899022874072489199950083824972050409923988108000106150212275946431511045,
  1061971861566008374904773580265282161203525714955836743016272382075807925884450633068244500684839584511336794410738266667733691736902604532627498525360159588796242598958967234454472508496936243518584684243760372134544101121608500084697241395847760641492276986136200133940852106379395524498947548440395557063027726693602590860599106929136276320183924282811376073418933504653617476827916996185628654109519071374301450,
  431592956405275620808773696127311661286427536365069361304677259766349594479074948849815729558574070334952857362299040249453059069056183581517875738667461519880619693056731230216341435828666956382287133381735121410238789764378568227763260734680163023801802340319012415952490771141618630661825913659768285326700848226105012576969445656178627322600101501127907803269943341995573352144811896774832228559222795879841914,
  459336463561920339818495273328030838753117986854648966007152815424919344614565921337004676528571273321885311450925142370599619319898029456642318874903196551212817058414015327479526818379652493965048612143696967165694060117937823429240896755514563416903072508613649822091949870628876413279554589096070267894063085931876340752175751163832685588497380200949398412411955890042945060107719358918302341881559112256250505,
  408602433528868646338103191408438901341824588937523550682357045238811998787531251742095396020390113518852250099068482791137855125080166858598497871911891553350826574940388512423600030952321789152165373796137293484544592867685139019580140854546208648253748986775407666803570502134726670351740863491514590496942923868765054324083602668985713771704409182981428529725534534665962728582880819353236613565543742609826465,
  631883964841086147812603746706512852734788634837468215254219238270884705124470083518673687324588048805739946401936724383181029663551310120634918792963787185429524865571311370623529298817011929892968132116928135075850103809495338913724884201304288443328193654652356187484665459832847874880224986225292447602640327099641304689491530346954491429675835852024470438387162398887505608390421260228080037547735080588032253,
  412331781472811764515932332412465382978845762301589412965362472870203701941613580524175723879052633276249873058996208198802051723735264944085279822064522594832389386127208367863372550814682791013530812278977279570597777987443750957960892403484150227003828018467218736799892239365452504266138005210592527393838344790283727831367564651300970252306113566155470074819747428865551707446995596750664419397939214402315122,
  1053281772913960807578946502688709736037090940852252628390683481168958668846837471039287229992709836671272312972100555140413480980638666462236596274092489037870630221495721366716978680224772240087140391621115182942376338387240288401969557654042854675769235804709242580557568644592064546748985300289971166295459386812188079163737396569839757812324008188989633817238481731550548022434547328781211304244137185009998298,
  677983732323488842598933340974796138399139667865348637410521857117795463948238604164539346970835113917082308046014464653330165590138694598445027491419009913752271460498229933301787133538361020689097012151077629220466758606792137667562367563303505577969042669932078413874009788049344552178808718255981792246453537665532777696038433403593413075875543642614318552912136087488901591565634835264864137809494524630082134,
  110360741465008689154353354822251406250230504086868786262395879795906604413261183911373932761552578812538206251508710485480159884030135819310237887802410306303391980874825637030919442587019631468839054770195215186348319032682341797472815879614144101533211303497992961459156824253887979739944548279500284671594993182893596319331582172044420703902375447091533901349]

private def model_packet0 : ClippedChartReplay 128 270 16 4 where
  core := ⟨⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP10041D3200N128 (by decide) (10041/6841:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7986809445209/10000000000000:ℚ),(42276627/100000000:ℚ),(11555387/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8513932102629/10000000000000:ℚ),(15867087/50000000:ℚ),(11555387/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(5625461/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973037681193/10000000000000:ℚ),(52819079/100000000:ℚ),(9936449/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8753118448317/10000000000000:ℚ),(31958661/100000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583820851323/5000000000000:ℚ),(53098351/100000000:ℚ),(164309/12500000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(30115237/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(50768909/100000000:ℚ),(36101863/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1658550709513/2500000000000:ℚ),(40442073/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(40442073/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(36101863/100000000:ℚ),(50768909/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(6547173/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩]
  capPower := ![![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 270 16 4 :=
  .split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3297999600610848424935980428393711556180803388663072911467507475422583470253363198538254222666032512186090672171900234306700007255246999135977618813564012391625482074822680410571029188851792335510723051580673614331182950567005075394943321420648579 (-73751763997128011890756821/19415881250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294636993863755137795853178014125413720312332629179646211385175066209402902021097256209569667241507920804329884638102090210555691152979838351808966759560110078814436493267103820775895643002449091064575663022419883698216130883393243627892697895043 (-1151196349634462564062293/303373144531250000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3280186286569654833118149307790774179751842736965438747580796574106805302172100677023291883835934083718382619980618151780778536000488559470746619516179924764569385786954653517091276464752293304071761221839330820120521639112713324163481846166519939 (-5868272950969145170837335417/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2627274577814672096490697664512090129287023316524869489085150256464969142859179099423787798738690824260692722849556602920780741779787924819570818686381811308648353015222564891594908915896115689180752877316910155285245733927731385689724035185328391 (-1472655942041654103775034181/388317625000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2735815526969697581651744497812415438987032836710128475944599863007279668773403719417378862128082020141507882742582112638309624590234744727462648137742042555795669200838839333075889065695784533944502758561292622176453888816525097320953591968629000 (-2971562938768875009740983809/776635250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2043401328602422360222360486030796347308490096578970075899246029091929739552512972184088211039618086543141619680422751935234137918213183260746578396753320881043417832085882609550992849116620636577457193820803000651047243331718811268156495873753219 (-2945591173575716314470005337/776635250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1374644464035063777657887829997806829774310316779928797943629703514326169832938687541696229616348183715843890501653094880431500010625515686729085220488260692863949292967275040542455009704690282640546830905021727233290544230883791544522228547620995 (-2941734147518286933943991391/776635250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2183525171837195609142161568452252565223854967696984875140363233313359407189529770043532882173531492561544246085976282185250175221566741839411460083744802459332393678456986666432673460818597252947552244209255117332147439911767137615935510455329032 (-191890977724890399647867031/50105500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1754674766889773402002763203907954467744475126227908069324492147520652729279918051118119665464657928714806183854679429945688994068004373937274091657806348828942366283189786573564810978376138607497760321009665531179758738344433735313026307285172489 (-738733356583559450790562593/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1108468970852826166462540125398011090059925045289704952189717377623408848955283540729798466922065126333348109942298408823090185771885609733976428924125563176186157156145300214668393510495682551857156031885364500211787157553934370300316819580911881 (-2947779917707479748399789491/776635250000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2860246068002031482655412510805033334094264738360730616679704187010910047163676237971652981886031069120058864914322795718965933274328292927946589825478758838873384843042205259773068405336155803060474520278523387477314654483073693360964272389931269 (-1486131783387633730023802587/388317625000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1972845088321335994238050327602738533446974369584025752446705944106401992143963707116440384804953643103866557581906218003435667510078109390512202148130583355925299483373263396858808084872586868853686365029507722221282317488113997466060678279266565 (-741644366813193611010738621/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1911874587632279173475505303511090698335254584964895794178125906722361822914619414139521048737081182020067166302886666040360744722108450898094295405102547973622571106757324538196572178870607081453062836840174841816554928821133087561414300548423941 (-5941202356359188926580073693/1553270500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1512204664095845413513622889660589301656607473097122648675207507168615740485736146129530211913460055675301542134811237814087347360609572431596097071927765130266642758617595461530430173275163701529466552363709550460382404199023155189966633004720391 (-23797017596314954745861361/6213082000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1000888293916929431691018213802880664482633821187192347459682712096688360280061180250596484709875167585714035338478189072371734896641836209994931861445123231881876585719681501001206197191317890076273277914373663683526901333529664665199229318705415 (-5927656922215885983027941409/1553270500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2981411131294381564492355521608211970289437868118780908318182337222317499496292603538363077872227240380994765076334048513163570519119808039284910066929757812952202711301983647216795158227336038146725982034189081193316808993140961754618558541791490 (-9222117793995992089702503/2426985156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2697376846128763563346890464814898378639214668581615010530707186789893284777271790517407748602619300242653998621929509268868963106124723031194025847807675803800059324658756301923747886203354142766062239080260958700052727897206223366990935123624194 (-74193909498034910341522497/19415881250000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2282706494811488271834197801709325336369020726332733430080418555526213081526240039183168863023525879368927211743511854496368310937749208805557868080128070608690024221446506320006872389656986541426022022314627883167241451810484545461594720696336640 (-74245981041485932921274919/19415881250000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2443097377211028629096748322194383023354600783582185487395109974276032921835384419372462743970930494580308670592908562323503849697259329859956458915779852703486985692998222761838830223410891744828743817019837018370724873192059745595396644118712449 (-1467454216534040755695993/388317625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1477211341102994368031074491461989470633024745506865858857669309883335919168849431072538482524417277148640068537471685104224659053585999875879038960507722366325873537380068794450563148957637145432299195306653498272756421521365162704777964193644807 (-1483905696979523056088231811/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1685273317311350635053123304356646907987782314512946383228870825638568083954891264963545723292571005088018592750629608010169378188277464193918409377167807853165747178697790069185907211000151235405146937103845988933801985876822477562663208563572995 (-72511972918832619443592507/19415881250000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3285194642628963266121714726488455190582027694858648648944970136587084469795845805415172697165414616188208467843735573244511081975430663738821007438879449830934019483072227908305407597341745060815912569477553733490296576256049263056150534900392067 (-73465413505076655490580571/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2726944463080829864956208931562196462353879483046287005601207033278875204793288815375259181021454581043923709633908318217097879512256852783797611465792897982966388766584844399709799549415564568932102392794721680655621512533385348647339932557328643 (-371769625398009441440205609/97079406250000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290620635185994082437336296084770026326976324778822289409749627378929741558370794961144056954711955854259253167599870989840334375512415726184099819852670491358788578464309491892480312923031213543525557911004656342346958613149664544870002142023940 (-5886940179138434565391986459/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2986846162136600008870516961024363259873351912070554911021104289576220543977482309142460258438281541945894739512192551180617837184668493983613248016893212194770164580692582270345938661479454313188232336612180827141540769486724731850298988963520772 (-2964362266154319197648166369/776635250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2512913441843134115029782786863306599359849165115942671244415530397184457158953984348308614619840630896532368991808815971873154023598848990461303018903966676295999337213352913877574871439935237212279806533878479949988191779065459602807755050737924 (-2964249337377423785408577729/776635250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2039567064021928410525802592716059419299445705767484700241470762479023728594716879386605576233848749035761663695231420426576646826444603972443505323449670176859760568499080153082796167988196272389790418622866680930717262297237635765198166235787524 (-5949867033617895955616617833/1553270500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1827112507258981317462983239053478506464379561453774914026657401954075048629471327624184166977129823793456573964869915846675303929943198292480680451662192463258922501731676519940424027670969894628003576862277737755255779989883012735330012064428294 (-118775581076234683202127/31065410000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2285255160999936739779931060013518798742986515206583392733109444016435073629005896708396724153511976962529596720946982640937613870074112962942367163994115611650089554014417880615465509094892974529715035868395440696538157778714985837565409664241926 (-92729343194950517158499433/24269851562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1610926154543582942026673105812641189606292186743442198047047062266038394016371838408080508554114942768558033845198998407853071041589341240144823093864260871491612220218667417789895202048380804560343899239920753873818310209872759004976785517203718 (-59328609846884770456273773/15532705000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2024733701258947687601905717839289304303542175806792031080899811234297527375564596512917980359229925204278957038124201669441493759873314414549675004750074139769689901643312817172408730572013538149499681956348029492842920685939463613566518345076998 (-2960624891749650863517272451/776635250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2512801153521961773087039676225779384308739403323046466110678480030601035370851085044183996970990945959171161871325047729311777532949150051461507553492124676850887667942797812896082637237303735729620907871666549231453447244419490137004659270811906 (-2321911808857397446845231/606746289062500000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2758926838947128426021336535996079266836743991265635424156489977380008071842314557047846414437397283448616649090118606832698733805086037431327258004753699931133819256508239391292614440255542910498855743835718476252366046762564307139291532173951105 (-72891649573485980267700417/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915578174758047527173433152521177959510994816353157363575970298205462021123589771758557718808965129330327261066958689471923154778261566870247245771399173009344876803519624806663967117116917198217926363619418238705324674633905124580608203003629833 (-593019480375942844439116689/155327050000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2313326147321929392335018388846635038458492382331256990495534218553174844480306607770159483412237157570707367885554092380145895654474233198220455685369348910758596387194314282194217500414362661030116491322653533661676233479673389779293787030864003 (-1470313453362907440741407763/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1564428969885062964698722025458090676216910311542462344154013905002370048862346236021009271088277040663099958498134982894107094864635875905339486370660789991742725887090023947064373338610220625492623552823095737176272864792274670958045601112940809 (-370077599331930736182501123/97079406250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2595819964871963722000223818966012984710590913768268850172652983834998709666432514612503213678113474449661095466539632613386024717749554580088064827486982877420391971282784550791248795612500760431619105252602227946317178901821340402818556801671429 (-594130446205819338096537459/155327050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1955680837763161928856241910157085591328935114012766416179915643709500219897165073833323788273964149987164108983881848685607944999619125506957046099348613391660263082112122204376636340198719229364488406465896066128739286254679247407086603253494023 (-1186816221713181148299955407/310654100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1457974588308900298530788588054741503866192322535264255366421300054917085643158414080654523187058673899256642355589541063541998723632725195926033657327821813088543816074662251730034426179056633576315623249717872922367614154358889358180175226867975 (-1185192819955372421964104991/310654100000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1544645361766679073739836709895728851837808254207107611122042482154848788806854123428139862092280538560087213012093300681993130469097607502809071994461410857470706343263661165119205182840009045861860828381205257393267539604204264171118486982033666 (-593383486727643526363011471/155327050000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (100211/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤270) (j : Fin n) :
    Fin 270 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet0 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet0.core.support (supportIndex_packet0 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough270 : ∀ j : Fin 14,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 14,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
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
    have valid := supportThrough160 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 32 := ⟨j.val-160,by omega⟩
    have atIndex : supportIndex_packet0 160 (by decide) offset=j := by
      apply Fin.ext
      change 160+(j.val-160)=j.val
      omega
    have valid := supportThrough192 offset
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
  by_cases h270 : j.val<270
  · let offset : Fin 14 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough270 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3297999600610848424935980428393711556180803388663072911467507475422583470253363198538254222666032512186090672171900234306700007255246999135977618813564012391625482074822680410571029188851792335510723051580673614331182950567005075394943321420648579 (-73751763997128011890756821/19415881250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3294636993863755137795853178014125413720312332629179646211385175066209402902021097256209569667241507920804329884638102090210555691152979838351808966759560110078814436493267103820775895643002449091064575663022419883698216130883393243627892697895043 (-1151196349634462564062293/303373144531250000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3280186286569654833118149307790774179751842736965438747580796574106805302172100677023291883835934083718382619980618151780778536000488559470746619516179924764569385786954653517091276464752293304071761221839330820120521639112713324163481846166519939 (-5868272950969145170837335417/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2627274577814672096490697664512090129287023316524869489085150256464969142859179099423787798738690824260692722849556602920780741779787924819570818686381811308648353015222564891594908915896115689180752877316910155285245733927731385689724035185328391 (-1472655942041654103775034181/388317625000000000000000000:ℚ) true))))

private theorem packedTree0OK_packet0 : packedTree0_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2735815526969697581651744497812415438987032836710128475944599863007279668773403719417378862128082020141507882742582112638309624590234744727462648137742042555795669200838839333075889065695784533944502758561292622176453888816525097320953591968629000 (-2971562938768875009740983809/776635250000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2043401328602422360222360486030796347308490096578970075899246029091929739552512972184088211039618086543141619680422751935234137918213183260746578396753320881043417832085882609550992849116620636577457193820803000651047243331718811268156495873753219 (-2945591173575716314470005337/776635250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1374644464035063777657887829997806829774310316779928797943629703514326169832938687541696229616348183715843890501653094880431500010625515686729085220488260692863949292967275040542455009704690282640546830905021727233290544230883791544522228547620995 (-2941734147518286933943991391/776635250000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2183525171837195609142161568452252565223854967696984875140363233313359407189529770043532882173531492561544246085976282185250175221566741839411460083744802459332393678456986666432673460818597252947552244209255117332147439911767137615935510455329032 (-191890977724890399647867031/50105500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1754674766889773402002763203907954467744475126227908069324492147520652729279918051118119665464657928714806183854679429945688994068004373937274091657806348828942366283189786573564810978376138607497760321009665531179758738344433735313026307285172489 (-738733356583559450790562593/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1108468970852826166462540125398011090059925045289704952189717377623408848955283540729798466922065126333348109942298408823090185771885609733976428924125563176186157156145300214668393510495682551857156031885364500211787157553934370300316819580911881 (-2947779917707479748399789491/776635250000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 270 16 4 :=
  .split 1 true packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 270 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2860246068002031482655412510805033334094264738360730616679704187010910047163676237971652981886031069120058864914322795718965933274328292927946589825478758838873384843042205259773068405336155803060474520278523387477314654483073693360964272389931269 (-1486131783387633730023802587/388317625000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1972845088321335994238050327602738533446974369584025752446705944106401992143963707116440384804953643103866557581906218003435667510078109390512202148130583355925299483373263396858808084872586868853686365029507722221282317488113997466060678279266565 (-741644366813193611010738621/194158812500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1911874587632279173475505303511090698335254584964895794178125906722361822914619414139521048737081182020067166302886666040360744722108450898094295405102547973622571106757324538196572178870607081453062836840174841816554928821133087561414300548423941 (-5941202356359188926580073693/1553270500000000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 270 16 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1512204664095845413513622889660589301656607473097122648675207507168615740485736146129530211913460055675301542134811237814087347360609572431596097071927765130266642758617595461530430173275163701529466552363709550460382404199023155189966633004720391 (-23797017596314954745861361/6213082000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1000888293916929431691018213802880664482633821187192347459682712096688360280061180250596484709875167585714035338478189072371734896641836209994931861445123231881876585719681501001206197191317890076273277914373663683526901333529664665199229318705415 (-5927656922215885983027941409/1553270500000000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 true packedTree3_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 270 16 4 :=
  .split 1 false packedTree0_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 270 16 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2981411131294381564492355521608211970289437868118780908318182337222317499496292603538363077872227240380994765076334048513163570519119808039284910066929757812952202711301983647216795158227336038146725982034189081193316808993140961754618558541791490 (-9222117793995992089702503/2426985156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2697376846128763563346890464814898378639214668581615010530707186789893284777271790517407748602619300242653998621929509268868963106124723031194025847807675803800059324658756301923747886203354142766062239080260958700052727897206223366990935123624194 (-74193909498034910341522497/19415881250000000000000000:ℚ) true))

private theorem packedTree9OK_packet0 : packedTree9_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2282706494811488271834197801709325336369020726332733430080418555526213081526240039183168863023525879368927211743511854496368310937749208805557868080128070608690024221446506320006872389656986541426022022314627883167241451810484545461594720696336640 (-74245981041485932921274919/19415881250000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2443097377211028629096748322194383023354600783582185487395109974276032921835384419372462743970930494580308670592908562323503849697259329859956458915779852703486985692998222761838830223410891744828743817019837018370724873192059745595396644118712449 (-1467454216534040755695993/388317625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1477211341102994368031074491461989470633024745506865858857669309883335919168849431072538482524417277148640068537471685104224659053585999875879038960507722366325873537380068794450563148957637145432299195306653498272756421521365162704777964193644807 (-1483905696979523056088231811/388317625000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1685273317311350635053123304356646907987782314512946383228870825638568083954891264963545723292571005088018592750629608010169378188277464193918409377167807853165747178697790069185907211000151235405146937103845988933801985876822477562663208563572995 (-72511972918832619443592507/19415881250000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 270 16 4 :=
  .split 1 false packedTree9_packet0 packedTree10_packet0

private theorem packedTree11OK_packet0 : packedTree11_packet0.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree10OK_packet0⟩

private def packedTree12_packet0 : ClippedChartTree 270 16 4 :=
  .split 2 true packedTree8_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 270 16 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3285194642628963266121714726488455190582027694858648648944970136587084469795845805415172697165414616188208467843735573244511081975430663738821007438879449830934019483072227908305407597341745060815912569477553733490296576256049263056150534900392067 (-73465413505076655490580571/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2726944463080829864956208931562196462353879483046287005601207033278875204793288815375259181021454581043923709633908318217097879512256852783797611465792897982966388766584844399709799549415564568932102392794721680655621512533385348647339932557328643 (-371769625398009441440205609/97079406250000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 270 16 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3290620635185994082437336296084770026326976324778822289409749627378929741558370794961144056954711955854259253167599870989840334375512415726184099819852670491358788578464309491892480312923031213543525557911004656342346958613149664544870002142023940 (-5886940179138434565391986459/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2986846162136600008870516961024363259873351912070554911021104289576220543977482309142460258438281541945894739512192551180617837184668493983613248016893212194770164580692582270345938661479454313188232336612180827141540769486724731850298988963520772 (-2964362266154319197648166369/776635250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2512913441843134115029782786863306599359849165115942671244415530397184457158953984348308614619840630896532368991808815971873154023598848990461303018903966676295999337213352913877574871439935237212279806533878479949988191779065459602807755050737924 (-2964249337377423785408577729/776635250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2039567064021928410525802592716059419299445705767484700241470762479023728594716879386605576233848749035761663695231420426576646826444603972443505323449670176859760568499080153082796167988196272389790418622866680930717262297237635765198166235787524 (-5949867033617895955616617833/1553270500000000000000000000:ℚ) true)))

private theorem packedTree14OK_packet0 : packedTree14_packet0.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 270 16 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1827112507258981317462983239053478506464379561453774914026657401954075048629471327624184166977129823793456573964869915846675303929943198292480680451662192463258922501731676519940424027670969894628003576862277737755255779989883012735330012064428294 (-118775581076234683202127/31065410000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2285255160999936739779931060013518798742986515206583392733109444016435073629005896708396724153511976962529596720946982640937613870074112962942367163994115611650089554014417880615465509094892974529715035868395440696538157778714985837565409664241926 (-92729343194950517158499433/24269851562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1610926154543582942026673105812641189606292186743442198047047062266038394016371838408080508554114942768558033845198998407853071041589341240144823093864260871491612220218667417789895202048380804560343899239920753873818310209872759004976785517203718 (-59328609846884770456273773/15532705000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2024733701258947687601905717839289304303542175806792031080899811234297527375564596512917980359229925204278957038124201669441493759873314414549675004750074139769689901643312817172408730572013538149499681956348029492842920685939463613566518345076998 (-2960624891749650863517272451/776635250000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 270 16 4 :=
  .split 0 false packedTree14_packet0 packedTree15

private theorem packedTree16OK : packedTree16.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK_packet0,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 270 16 4 :=
  .split 1 false packedTree13_packet0 packedTree16

private theorem packedTree17OK : packedTree17.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 270 16 4 :=
  .leaf (decodeClippedLeaf 16 2512801153521961773087039676225779384308739403323046466110678480030601035370851085044183996970990945959171161871325047729311777532949150051461507553492124676850887667942797812896082637237303735729620907871666549231453447244419490137004659270811906 (-2321911808857397446845231/606746289062500000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 270 16 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2758926838947128426021336535996079266836743991265635424156489977380008071842314557047846414437397283448616649090118606832698733805086037431327258004753699931133819256508239391292614440255542910498855743835718476252366046762564307139291532173951105 (-72891649573485980267700417/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1915578174758047527173433152521177959510994816353157363575970298205462021123589771758557718808965129330327261066958689471923154778261566870247245771399173009344876803519624806663967117116917198217926363619418238705324674633905124580608203003629833 (-593019480375942844439116689/155327050000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2313326147321929392335018388846635038458492382331256990495534218553174844480306607770159483412237157570707367885554092380145895654474233198220455685369348910758596387194314282194217500414362661030116491322653533661676233479673389779293787030864003 (-1470313453362907440741407763/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1564428969885062964698722025458090676216910311542462344154013905002370048862346236021009271088277040663099958498134982894107094864635875905339486370660789991742725887090023947064373338610220625492623552823095737176272864792274670958045601112940809 (-370077599331930736182501123/97079406250000000000000000:ℚ) true)))

private theorem packedTree19OK : packedTree19.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 270 16 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2595819964871963722000223818966012984710590913768268850172652983834998709666432514612503213678113474449661095466539632613386024717749554580088064827486982877420391971282784550791248795612500760431619105252602227946317178901821340402818556801671429 (-594130446205819338096537459/155327050000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1955680837763161928856241910157085591328935114012766416179915643709500219897165073833323788273964149987164108983881848685607944999619125506957046099348613391660263082112122204376636340198719229364488406465896066128739286254679247407086603253494023 (-1186816221713181148299955407/310654100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1457974588308900298530788588054741503866192322535264255366421300054917085643158414080654523187058673899256642355589541063541998723632725195926033657327821813088543816074662251730034426179056633576315623249717872922367614154358889358180175226867975 (-1185192819955372421964104991/310654100000000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.checkList model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 270 16 4 :=
  .split 0 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 270 16 4 :=
  .leaf (decodeClippedLeaf 16 1544645361766679073739836709895728851837808254207107611122042482154848788806854123428139862092280538560087213012093300681993130469097607502809071994461410857470706343263661165119205182840009045861860828381205257393267539604204264171118486982033666 (-593383486727643526363011471/155327050000000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.checkList model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 270 16 4 :=
  .split 2 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.checkList model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 270 16 4 :=
  .split 1 false packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.checkList model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 270 16 4 :=
  .split 2 true packedTree17 packedTree24

private theorem packedTree25OK : packedTree25.checkList model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 270 16 4 :=
  .split 1 true packedTree12_packet0 packedTree25

private theorem packedTree26OK : packedTree26.checkList model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree25OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  rw [show tree_packet0=packedTree26 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree26OK

private theorem numeric310Signed330TailsG0S6CompactSplitPartTbjcGrouped4Support16 (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100211/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (100211/32000:ℚ) (10041/3200:ℚ) (10041/6841:ℚ) supportGrid310SharedP10041D3200N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP10041D3200N128,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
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

private def supportWords_packet1 : Array ℕ := #[497073531217013515689136233956642904613875129652171221262981018781788602824530492812257687421244478873666330447543152638521054215645062737056483434713672537133982197164180989613408842833175260499127742700210412453133408123263804910588791297982641592150791707065705503635866421440426506446594302474640278302637371386213734292762046907544102100675842642688059491019326040563002629511021378474719278357689981815706921,
  865444355165914564778098442500539024605816553005394927341911743806586268260165238808625732147408147076479918504877121298737707416911519956046615193281100831528777945176140209910253320004937934982341433767330569802287079652664237939565442966092294059595788368543185948860693570515579139391992049775565262591621230360423199732590613407685870855195441797965013858925452450404369858865215043262427675705341983261053965,
  1026908342944272187583628840613399985503498713248434753843986720385324630726034849877371041481139342962401273180628886435236400324132679567980885621636980839870641982770014599282570946730591922749328300137508039395546031468235815270125967549955838765826145049625103346613136393237074709741791592524726128781887203594523211128272387805439843588114549712246942952070534672508178788082339785821933651173240851067909289,
  461192093738146532811716978188038874852662866079676963384173685359624997039982995011219356000310913835734888985804342307154569094174844890876831461486418260702926124361007628383542829469196623122021858586218313010977337200428355670267577299610845289355304061778604626104677903348713169883956749133116893020701015175297593037094942633886410728862217514126867761976285876341493207215798233427625480564409823814048619,
  790004421754072693284400063999945242949389235780311675457159775422925269594827452800612614889805593851445851832393571372194135218848877826339128423599013464421713265311754569385189652025225698407743289923313993129097343798947609882090783159469986507763740550749445970467336387810582093178786912106395626613670625594837622607913017956667234758519679461774570107944392755132894727162683474279362040130676339119735665,
  613828153095160179994623921217924846020633112347461004686834582749394206770751336303614370312131122847225603545155013998648645092064962034895851668985421671136954761115293917448446847880320957273642346532774749896367744419619669940802423392989289983159308693510101437150748310049929961216695156711456778499548379268576797865659674185253401261821459310389844716359838741268805334723064542001976922305891219989859696,
  491821919689957321152297751403661630817535518664822313572938483019572308511026720296266816992679841504622878165298083413347895966994880118752361391264621136622745885038393736045853821154775242225284348368047039103958686765394108590808199255391453767811516419759573882995507433486928563559277550049580887843550011677885505555707565588687150723932233577823273904196456039758504997359168871389677245660396040426358100,
  384067259237413886278607858491052785325262641703985892715069211476383487476207224702436663711371314179114700759602414598315142462898379873053170517284829092025241966330486749323632863844185637417651056758761886012390575519259660060018291441180173751551793374029454669459001334024897911873726934916695578156804790867538269592867200429080687894107961767106840484369855249735824791851584130012124065349137966408074926,
  179727209916684248314685505941731188843149690232060687867386087878967518803472000332421238230056860360547441401912151871974180902556826128141618283120971238887596680091419117832113098253631350614756862901201049683446847385468655897504087548863032502613608068535857101120822189169432126533581064060279504554625600820638633020330698674361012711469909877208926146157]

private def model_packet1 : ClippedChartReplay 128 142 14 4 where
  core := ⟨⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP10041D3200N128 (by decide) (10041/6841:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7666886435671/10000000000000:ℚ),(30115237/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(702103/10000000:ℚ),(702103/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(40442073/100000000:ℚ),(30115237/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(6598609/25000000:ℚ),(50768909/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1787636159513/2500000000000:ℚ),(30115237/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(36101863/100000000:ℚ),(50768909/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575975273243/2500000000000:ℚ),(50768909/100000000:ℚ),(6598609/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5219758622757/10000000000000:ℚ),(45809289/100000000:ℚ),(45809289/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1454632434513/2500000000000:ℚ),(50768909/100000000:ℚ),(36101863/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(6547173/100000000:ℚ),(21264253/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1658550709513/2500000000000:ℚ),(40442073/100000000:ℚ),(40442073/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(6547173/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4112313101323/5000000000000:ℚ),(21264253/50000000:ℚ),(1538959/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7986809445209/10000000000000:ℚ),(42276627/100000000:ℚ),(11555387/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(20310126933/50000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(20310126933/50000000000:ℚ),(20310126933/50000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩],![⟨(1141028118743/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(130194516777/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(1141028118743/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1141028118743/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 142 14 4 :=
  .split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2816048801337295354215379610344194272327125155127283966405808883738709174763342076770123797237695596510668450492426658573235455061880742947796276912385628973129039323276409407214365709242636604303538248776301490618838173261355845668085847567696128 (-73722574372244088894143049/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2767486173161258732969359499815166773154270892434883479229122297540490194198355911521347254921499090402441588955157829622603387131081691121311739417347608246417360887053638413753381275506704280767281450630404470414363781987533058878771141514268801 (-9161340097667122140400791/2426985156250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2354536482130843205275861871877509678424950431505349425462258881785261409470269125598393195171763759697301615374515490355198896640475748321939194890644381938422642202629450068757207759699523210002782389356894657409233222678335171859947928046076164 (-73859958052776493128959973/19415881250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2789741609020525477744064368793643238048707914783961015683277917545285422520606416812082701051356373088148256167257201330693228309271095629648046092787986660804512596312478484283137911541409880738156388090675838293812084015881636857019282696495233 (-293576199796859618310897237/77663525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778751586519539713979162223588570290404029058915587922644564196803240910620625546901623685625047082296133797640131202298512878806730120891529150274917971794646377695605003502415097941629439995252975412132264800265490643842121696819955505925869830 (-5906259673929589661050645269/1553270500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2272092292133981410876516973885868442164183075264911724999620017961912906886448259244599965256967759242108560269492658169912272425967724070581563740019460309485033912545605357695643578419495766722819734718275109713010427970954863193210258014462081 (-1473398870524896514569673071/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 428240855377883871993149765755328816235059056946730290234812002511204333631884814895915120508225934254341697901111561655811200025553558383989608436294597629356641537020162458068716195206721006117891520408073994261769913553553684967232643462816007 (-5891736377731786948063012047/1553270500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2118336266423676003570518002245722704684083806942299578520825089787050384049498844306888083489616041996653197562403989703939668337993782083016371978352555472293660047161571573365902086297889579423290322070014809575267264526809791092440576957689985 (-18479603094163502729759049/4853970312500000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2264957907394770111510396951457386127315899021042271111187661347465046364401045040991507582573018060224487864664122081413113337384235655411233801105689973125334171886342603651786820862893989576791377030126110527856181135139114908711989375208685697 (-1198329609552303149239929/313159375000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1954631458991787687753866047022051580587979123763798586242872315668481424915898241841718976900993556440914103991606833429765451714507833432815915421438173538450433830592564119867870759453789526288699708169575792058071291945217485349679536123023622 (-369582550065561022302055593/97079406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630573823727103075113383195296552902375561329423047111780564985506015001628044416186653477436070869576051146469956365634690817966913596471341464275867273689705671511043377336118648821158316563990945373410067914053287934289475248311584504787697927 (-2961380545552502947898991639/776635250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1394199301955150716188162268167836112446173583258260429652067061503266016793380767399794884062613242698483268799403692314997300424647727153438890141433313101952151756747395425417034691663003044095444386718871965861672649667695757277425133432766593 (-18131972818604519964937473/4853970312500000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2166813122054682405514855015787032450491490515843807547344847486993150340798905004280492264025548355448844432191414630666272603370567985246035969981080511902638265336624341336067556620162162416263120230933135271298742138141959752330476133891059841 (-73638583239628151984959167/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2098460478215143260572013274644473264809470495630497370046409336543974353570769923372393346981756791246442036946927758299519289052429329871511812150623157226234534735936636414709372930062264486507341890784102539255922852764566631632383645083594881 (-470674902909278763141861/125263750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1884799662013129268024934583150650330094026660777316394989650793572366510939692984305010419354849794291099748771180001074165696083781679535565284053935215600639733356449504212993806804828968462645658009688209402354749957146267870102696018809258244 (-71940380525225985136610571/19415881250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1583084876109416784170521947408587322376510174888242125825711535151823431660164904906036087622809016945689993792848985758320118002621584587776254511860777589236197739103336947338615120719049626958931592144944618620952607297850143854477327756456065 (-1478990860360821275459688231/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1323992324976917867777065115769885490303505372025423555398681218515283222521631533351505550201109251027936527495211661763995156752503632894512434510656033033624080621221645877794114197087646786382625476109665278375178333067880569887023439829270790 (-807574021354771841793849/211042187500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1036228666223466683662603470260743297646484254769832741891378139298002801827513519089703631048737050758113197398943350871966216026268625531010867159939773944761556874806881062029615726504417315429732138541897630838170146936829963430653553706270983 (-296751609127028167431898971/77663525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1409824621666693267358330887230248993811803353311177156542321322408705506564215188371804430280990092416041776911380054871875222189334310335448132361693834846735024219992201478007482163252428848094188056434295191378930751275383171539878735964844161 (-36268791993204364972982853/9707940625000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2306254535687340655588420721260480146814695996693442480953527808173026833176026708637567353373266038440131752464622550030162454173243071727994661143631368939700912244495043373319060432788410355916176109819904568567830947296960071664683792747905280 (-14872096847322969262659/3883176250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910657701045209988596849715969011224547157779921064537908479671083563701554364588222465283737622576538345357434156181938377985020526685163030939204444786938769482777158924018338606979662952619690896733248131308570019101256766007266704144011038849 (-737900663103986939808661893/194158812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2034976891445900515979020473160952201324369812894476958782426019076734116451011272280448725449522015519621440860424509796994880021493037905354218445071272968787193776554353690102449571152204690824604187272303508960046110387763400599095687173615745 (-5835889278753444025761252321/1553270500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2038226610792399817557016236604467007337503677021231728110519701234491245545387863446802407969086191639164411756165550655607888404558701782610893228412508080163790185462865478886836025218367257010863747642722815915077181605637819145852996304068870 (-5921722770947957014574617251/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1485424433458311442980584721050591909618912369390007750099417311234716497679019944757522538698058881316432734752647919078891361559385465057245642162020597554809930130665409695429776925973228522725736721957277090285000676771970605997871595602243713 (-128535169359089116215006879/33766750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 818667243906737747862769549746923164257275399289076092401116897381629948074354772495409587879600853717188291791556074392737556950196368764901954552277711291520649937148431221579436250038417144551866164509101434317812424352678842402144010948342024 (-47958390262635426596983083/12526375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 351435018569580955467521529550119494137252869879271595120643954889640827871292936120982640452697003939464406213730091021832046956918274580439374136472484575372104306870674024888549173761788610176838054914865694902916009220599330705359581239459969 (-11875349975048268930185259/3131593750000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (100211/32000:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤142) (j : Fin n) :
    Fin 142 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128_packet1 : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 32,((model_packet1.core.support (supportIndex_packet1 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough142 : ∀ j : Fin 14,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
  have packed : ∀ j : Fin 14,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP10041D3200N128 (10041/6841:ℚ) := by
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
  by_cases h142 : j.val<142
  · let offset : Fin 14 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough142 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 142 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2816048801337295354215379610344194272327125155127283966405808883738709174763342076770123797237695596510668450492426658573235455061880742947796276912385628973129039323276409407214365709242636604303538248776301490618838173261355845668085847567696128 (-73722574372244088894143049/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2767486173161258732969359499815166773154270892434883479229122297540490194198355911521347254921499090402441588955157829622603387131081691121311739417347608246417360887053638413753381275506704280767281450630404470414363781987533058878771141514268801 (-9161340097667122140400791/2426985156250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2354536482130843205275861871877509678424950431505349425462258881785261409470269125598393195171763759697301615374515490355198896640475748321939194890644381938422642202629450068757207759699523210002782389356894657409233222678335171859947928046076164 (-73859958052776493128959973/19415881250000000000000000:ℚ) true))

private theorem packedTree0OK_packet1 : packedTree0_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 142 14 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2789741609020525477744064368793643238048707914783961015683277917545285422520606416812082701051356373088148256167257201330693228309271095629648046092787986660804512596312478484283137911541409880738156388090675838293812084015881636857019282696495233 (-293576199796859618310897237/77663525000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1778751586519539713979162223588570290404029058915587922644564196803240910620625546901623685625047082296133797640131202298512878806730120891529150274917971794646377695605003502415097941629439995252975412132264800265490643842121696819955505925869830 (-5906259673929589661050645269/1553270500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2272092292133981410876516973885868442164183075264911724999620017961912906886448259244599965256967759242108560269492658169912272425967724070581563740019460309485033912545605357695643578419495766722819734718275109713010427970954863193210258014462081 (-1473398870524896514569673071/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 428240855377883871993149765755328816235059056946730290234812002511204333631884814895915120508225934254341697901111561655811200025553558383989608436294597629356641537020162458068716195206721006117891520408073994261769913553553684967232643462816007 (-5891736377731786948063012047/1553270500000000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 142 14 4 :=
  .leaf (decodeClippedLeaf 16 2118336266423676003570518002245722704684083806942299578520825089787050384049498844306888083489616041996653197562403989703939668337993782083016371978352555472293660047161571573365902086297889579423290322070014809575267264526809791092440576957689985 (-18479603094163502729759049/4853970312500000000000000:ℚ) true)

private theorem packedTree2OK_packet1 : packedTree2_packet1.checkList model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 142 14 4 :=
  .split 2 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 142 14 4 :=
  .split 0 false packedTree0_packet1 packedTree3_packet1

private theorem packedTree4OK_packet1 : packedTree4_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree3OK_packet1⟩

private def packedTree5_packet1 : ClippedChartTree 142 14 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2264957907394770111510396951457386127315899021042271111187661347465046364401045040991507582573018060224487864664122081413113337384235655411233801105689973125334171886342603651786820862893989576791377030126110527856181135139114908711989375208685697 (-1198329609552303149239929/313159375000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1954631458991787687753866047022051580587979123763798586242872315668481424915898241841718976900993556440914103991606833429765451714507833432815915421438173538450433830592564119867870759453789526288699708169575792058071291945217485349679536123023622 (-369582550065561022302055593/97079406250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630573823727103075113383195296552902375561329423047111780564985506015001628044416186653477436070869576051146469956365634690817966913596471341464275867273689705671511043377336118648821158316563990945373410067914053287934289475248311584504787697927 (-2961380545552502947898991639/776635250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1394199301955150716188162268167836112446173583258260429652067061503266016793380767399794884062613242698483268799403692314997300424647727153438890141433313101952151756747395425417034691663003044095444386718871965861672649667695757277425133432766593 (-18131972818604519964937473/4853970312500000000000000:ℚ) true)))

private theorem packedTree5OK_packet1 : packedTree5_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6_packet1 : ClippedChartTree 142 14 4 :=
  .split 1 true packedTree4_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 142 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2166813122054682405514855015787032450491490515843807547344847486993150340798905004280492264025548355448844432191414630666272603370567985246035969981080511902638265336624341336067556620162162416263120230933135271298742138141959752330476133891059841 (-73638583239628151984959167/19415881250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2098460478215143260572013274644473264809470495630497370046409336543974353570769923372393346981756791246442036946927758299519289052429329871511812150623157226234534735936636414709372930062264486507341890784102539255922852764566631632383645083594881 (-470674902909278763141861/125263750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1884799662013129268024934583150650330094026660777316394989650793572366510939692984305010419354849794291099748771180001074165696083781679535565284053935215600639733356449504212993806804828968462645658009688209402354749957146267870102696018809258244 (-71940380525225985136610571/19415881250000000000000000:ℚ) true))

private theorem packedTree7OK_packet1 : packedTree7_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 142 14 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1583084876109416784170521947408587322376510174888242125825711535151823431660164904906036087622809016945689993792848985758320118002621584587776254511860777589236197739103336947338615120719049626958931592144944618620952607297850143854477327756456065 (-1478990860360821275459688231/388317625000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1323992324976917867777065115769885490303505372025423555398681218515283222521631533351505550201109251027936527495211661763995156752503632894512434510656033033624080621221645877794114197087646786382625476109665278375178333067880569887023439829270790 (-807574021354771841793849/211042187500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1036228666223466683662603470260743297646484254769832741891378139298002801827513519089703631048737050758113197398943350871966216026268625531010867159939773944761556874806881062029615726504417315429732138541897630838170146936829963430653553706270983 (-296751609127028167431898971/77663525000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1409824621666693267358330887230248993811803353311177156542321322408705506564215188371804430280990092416041776911380054871875222189334310335448132361693834846735024219992201478007482163252428848094188056434295191378930751275383171539878735964844161 (-36268791993204364972982853/9707940625000000000000000:ℚ) true))

private theorem packedTree8OK_packet1 : packedTree8_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9_packet1 : ClippedChartTree 142 14 4 :=
  .split 0 false packedTree7_packet1 packedTree8_packet1

private theorem packedTree9OK_packet1 : packedTree9_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet1,packedTree8OK_packet1⟩

private def packedTree10_packet1 : ClippedChartTree 142 14 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2306254535687340655588420721260480146814695996693442480953527808173026833176026708637567353373266038440131752464622550030162454173243071727994661143631368939700912244495043373319060432788410355916176109819904568567830947296960071664683792747905280 (-14872096847322969262659/3883176250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1910657701045209988596849715969011224547157779921064537908479671083563701554364588222465283737622576538345357434156181938377985020526685163030939204444786938769482777158924018338606979662952619690896733248131308570019101256766007266704144011038849 (-737900663103986939808661893/194158812500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2034976891445900515979020473160952201324369812894476958782426019076734116451011272280448725449522015519621440860424509796994880021493037905354218445071272968787193776554353690102449571152204690824604187272303508960046110387763400599095687173615745 (-5835889278753444025761252321/1553270500000000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 142 14 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2038226610792399817557016236604467007337503677021231728110519701234491245545387863446802407969086191639164411756165550655607888404558701782610893228412508080163790185462865478886836025218367257010863747642722815915077181605637819145852996304068870 (-5921722770947957014574617251/1553270500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1485424433458311442980584721050591909618912369390007750099417311234716497679019944757522538698058881316432734752647919078891361559385465057245642162020597554809930130665409695429776925973228522725736721957277090285000676771970605997871595602243713 (-128535169359089116215006879/33766750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 818667243906737747862769549746923164257275399289076092401116897381629948074354772495409587879600853717188291791556074392737556950196368764901954552277711291520649937148431221579436250038417144551866164509101434317812424352678842402144010948342024 (-47958390262635426596983083/12526375000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 351435018569580955467521529550119494137252869879271595120643954889640827871292936120982640452697003939464406213730091021832046956918274580439374136472484575372104306870674024888549173761788610176838054914865694902916009220599330705359581239459969 (-11875349975048268930185259/3131593750000000000000000:ℚ) true))

private theorem packedTree11OK_packet1 : packedTree11_packet1.checkList model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 142 14 4 :=
  .split 0 false packedTree10_packet1 packedTree11_packet1

private theorem packedTree12OK_packet1 : packedTree12_packet1.checkList model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree11OK_packet1⟩

private def packedTree13_packet1 : ClippedChartTree 142 14 4 :=
  .split 1 true packedTree9_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.checkList model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 142 14 4 :=
  .split 1 false packedTree6_packet1 packedTree13_packet1

private theorem packedTree14OK_packet1 : packedTree14_packet1.checkList model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree13OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  rw [show tree_packet1=packedTree14_packet1 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree14OK_packet1

private theorem numeric310Signed330TailsG0S6CompactSplitPartTbjdlGrouped4Support16 (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(100211/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (100211/32000:ℚ) (10041/3200:ℚ) (10041/6841:ℚ) supportGrid310SharedP10041D3200N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP10041D3200N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (100211/32000 : ℝ)≤p) (hU : p≤(10041/3200 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(353657822029/310654100000:ℚ),(3696547985829/1553270500000:ℚ),(877/1250:ℚ),(1238738401323/5000000000000:ℚ),(1724778898959/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).Contains X (![![0,1,2],![1,0,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S6CompactSplitPartTbjcGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Signed330TailsG0S6CompactSplitPartTbjdlGrouped4Support16⟩

#print axioms solution
