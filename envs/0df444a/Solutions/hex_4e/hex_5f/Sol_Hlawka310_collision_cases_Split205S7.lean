-- Prove2me | solution 1 for Hlawka310.collision_cases_Split205S7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T20:42:37.014012+00:00
-- url     : https://prove2.me/submissions/09ee94c8-4032-4a30-a87c-6f0b38e3962e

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

private def gridExponents310SharedP16D5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113837847004, 10113837847007), (10228077524619, 10228077524622), (10342717343856, 10342717343859),
  (10457755635690, 10457755635693), (10573190750668, 10573190750671), (10689021058540, 10689021058543), (10805244947890, 10805244947893),
  (10921860825779, 10921860825782), (11038867117403, 11038867117406), (11156262265751, 11156262265754), (11274044731280, 11274044731283),
  (11392212991589, 11392212991592), (11510765541116, 11510765541119), (11629700890822, 11629700890825), (11749017567906, 11749017567909),
  (11868714115506, 11868714115509), (11988789092422, 11988789092425), (12109241072839, 12109241072842), (12230068646059, 12230068646062),
  (12351270416238, 12351270416241), (12472845002130, 12472845002133), (12594791036839, 12594791036842), (12717107167574, 12717107167577),
  (12839792055409, 12839792055412), (12962844375053, 12962844375056), (13086262814623, 13086262814626), (13210046075420, 13210046075423),
  (13334192871714, 13334192871717), (13458701930529, 13458701930532), (13583571991441, 13583571991444), (13708801806371, 13708801806374),
  (13834390139391, 13834390139394), (13960335766524, 13960335766527), (14086637475563, 14086637475566), (14213294065880, 14213294065883),
  (14340304348246, 14340304348249), (14467667144656, 14467667144659), (14595381288154, 14595381288157), (14723445622661, 14723445622664),
  (14851859002814, 14851859002817), (14980620293800, 14980620293803), (15109728371198, 15109728371201), (15239182120822, 15239182120825),
  (15368980438570, 15368980438573), (15499122230274, 15499122230277), (15629606411553, 15629606411556), (15760431907670, 15760431907673),
  (15891597653394, 15891597653397), (16023102592856, 16023102592859), (16154945679421, 16154945679424), (16287125875552, 16287125875555),
  (16419642152683, 16419642152686), (16552493491088, 16552493491091), (16685678879760, 16685678879763), (16819197316290, 16819197316293),
  (16953047806741, 16953047806744), (17087229365537, 17087229365540), (17221741015346, 17221741015349), (17356581786967, 17356581786970),
  (17491750719216, 17491750719219), (17627246858822, 17627246858825), (17763069260320, 17763069260323), (17899216985942, 17899216985945),
  (18035689105518, 18035689105521), (18172484696374, 18172484696377), (18309602843233, 18309602843236), (18447042638119, 18447042638122),
  (18584803180260, 18584803180263), (18722883575995, 18722883575998), (18861282938680, 18861282938683), (19000000388603, 19000000388606),
  (19139035052890, 19139035052893), (19278386065419, 19278386065422), (19418052566736, 19418052566739), (19558033703970, 19558033703973),
  (19698328630751, 19698328630754), (19838936507127, 19838936507130), (19979856499485, 19979856499488), (20121087780474, 20121087780477),
  (20262629528926, 20262629528929), (20404480929783, 20404480929786), (20546641174017, 20546641174020), (20689109458565, 20689109458568),
  (20831884986248, 20831884986251), (20974966965707, 20974966965710), (21118354611330, 21118354611333), (21262047143187, 21262047143190),
  (21406043786957, 21406043786960), (21550343773866, 21550343773869), (21694946340623, 21694946340626), (21839850729352, 21839850729355),
  (21985056187530, 21985056187533), (22130561967928, 22130561967931), (22276367328547, 22276367328550), (22422471532558, 22422471532561),
  (22568873848244, 22568873848247), (22715573548943, 22715573548946), (22862569912987, 22862569912990), (23009862223650, 23009862223653),
  (23157449769089, 23157449769092), (23305331842291, 23305331842294), (23453507741022, 23453507741025), (23601976767768, 23601976767771),
  (23750738229687, 23750738229690), (23899791438557, 23899791438560), (24049135710727, 24049135710730), (24198770367063, 24198770367066),
  (24348694732903, 24348694732906), (24498908138008, 24498908138011), (24649409916512, 24649409916515), (24800199406879, 24800199406882),
  (24951275951852, 24951275951855), (25102638898415, 25102638898418), (25254287597738, 25254287597741), (25406221405143, 25406221405146),
  (25558439680053, 25558439680056), (25710941785954, 25710941785957), (25863727090351, 25863727090354), (26016794964724, 26016794964727),
  (26170144784491, 26170144784494), (26323775928966, 26323775928969), (26477687781319, 26477687781322), (26631879728534, 26631879728537),
  (26786351161377, 26786351161380), (26941101474350, 26941101474353), (27096130065660, 27096130065663), (27251436337178, 27251436337181),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP16D5N128[i.val]!⟩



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

private def supportWords : Array ℕ := #[667278759979024283446478965757920436070139700454931341002818516551034004842047657752221766520076872193609109709824185473983920501095464289314902044897759854176268659907685827226081464825563450958708417584756643640668722774152755757517090713947996892402596270124920189279439751272403410444160207520281009497212627628145659190238002923048445564548677954803161623086573045829160636471905366101580344520946127052798404,
  605302403755382068933720041575343931297301886162983152708710658828980153687716569013477912671850295735184460736541183922223252544298596102176055189009843300499235664628246248366985938439394620285478244394243292524254678647280443099146403362656591713733116457605741749277526392127718998016180434782309710733811877588637376684575626692669628485276797994768363051628516934315383163011683135230670586445343840894224146,
  434732755714808582210929817394473402488568283213367843849330972725707746666393769745283738348718743047459609438229359498755120703504698779433590887094868997328401798313507070346011375080997100479626520218124729810073726806021419398481303417973182311167577033339474396306864762746320214656377452585911662125309616981619050631188604422072823712917624537332839918681753811107267858731864289167668955620242480184522663,
  441757504913821913151811360116247318153335298695656104779144594002668099255355025669513026453436442856419173774457326595665551892614322062817286868455246648263464620970434424447604027882293384726648245696733189791879378005558563833113046716527865018256962336004965127107462847775512581148392017600881454030794036908266159438113430114921706140081715031733646192256698391047062623507502834763568506246427119973196878,
  796394761343967961309174733598767683830236654237393347622079802673833260220144773129452087798555180488022834298647663944780505559326530355284195580729720462061129319046762443694820600850189679860621924045022963417569858977583447088347524541074073252809822955293877683374682946628773182893723855236413452419926371552484072046712859691632907376597593055715006749184784985550221198433411844567878122554501834991758387,
  653324078500243689259193395139906287483958284300997829406687234592426554230972386509094880856113618720398819592576454507578757698768931168414265197624510062016166377702405067672736087835545429894400382424856156584218974091182841711741364007796057228085042246684155188982333675203689551095493401639207229909589782112309295599100467081829164636422263353840561510762765598983781497326816891037492558433668883264167707,
  819671194264471180109026730836877570286800371181712706753957750571341508176177870811871326312535142248716042757678578090915414490173907751749346108094965853782737877320812695579733699758281426067191079985752177626596332985420945905223597164907227278037756044995436937294190862642429701643041329898932252964365855679491025027296203485970320205452158825780739864194604985823710700827556377507286472590641470854166059,
  845515450038712291521013694782399674702621442235826419355866204140608502573988854503146389290017954357776775774897718572085741126561441536377099266518501823081312642126386915033115752207724470600660866981147468960763490831379106692657698826570729144146855041790148234114551553773595993032307719094902116427951176033901723097675773605653920078299109357300886768629596932808034966578728669529690912658705215599661718,
  299037773127353740044839466863530278143227239110619064237898317678627625450330267901592059671480515302710917143441637711262496295209996685899224114824950555731084758967955149589496713822046973818778231929499585696010789135891246897210311545107572914229738233361524528101614664598976605045548002532098136203210456245351977132769877417909310779779747900562493218318800143306589502744462152477722038876927201052968013,
  532999646147785417064129559113269888362251309391170060264091366549313821522017812989899917615973551133592172042108063463035461578138210131480720354684294013303355689879198687587888590872137586708759242696062923245954145508948721035396354973298381646188385728145171170932601968097072511965178514286831083578783070837403884273560844871903889356986800727252254701840941995929921155851753228271348415159225197082889151,
  543363681845017997061093876265688403812657876536956214263257796931280189755440406474212717914989182866326743131419911874573005342770585491825914172928634299788644268054679407714585361801483070033475729821542562866707456694106610877887891582827416383018978611365899804411617480368424724039293321972779669298205333787865831607077609719882779880045950867081055290912095596279612668618297984740772000691534702614253819,
  667809182006664811064920960386637501465671494261519444035862248299772246814675413440023437094540250043713548911055140451941156289069859820839007345007649103261276240672788043815772000677925104833268911167691487277120053323782100616522498790733220760115316234293508448269721615644505626000204939162479994550822389159715227190079396543610917485558955782582147924930948180652818503715304008876100960469627091509791424,
  847592016167913679711045049601844132375334027526195272562133097621387599728647866097999803105130651479042628477562190925176561667060057044435546991376576155104411838911311128553330836853394988037486681331999641818019680551844095944116011451282515441297090159808742836872693294841840802408550096857706785002930403936341389938823662228012703906985173502090020662803880711763753576860901622501842590782486943227873875,
  668306329438742041088868481156888073685370838118728014302922442395199528695698874566503068939916122460624219543635978473252722196889510151204217361374163336864301593174449224697882573840924550153008134210573957037230899120806766104636184032060583515684324229918068825689248692780297064818566127568981222659205966393906603929525600199917185236354816187048722432357492231343679097807348811071471439249144330755985407,
  838069472777769236294695007965631631180080666024011302833500332782145377589230270439699559406795760128243472654901783382730106557536564707497469245378536506344344921983978653745498083761517794672866243017153319536606283792335872090896379968180189133026182248777949464327372877627868589546521723832296985772764252914165474831076150225196376024006926580626777695461525588620378964875218750592644661700769555486644507,
  934926352137620594145596108703725653794682424014365159306577617958323018076751470163648738937751441599130786431499765728825354238296389096524138280184365284803011384747794744905634423120618876880296553356392595820081275355982533835829224135742464458405070707392086787773002081318269799490612232653040697221013107310390468784245019903667561700784663305522637659780067603583162838729026359486573010569686282020033684,
  872306588095531837375095762388582739247503279639916077967032491169211725857619751870052964146371419805807187086467530228864827249894926472331231403805590373424915763574432332589530178906539301217666254320683278571352117606057405745113944305473914752405264317916421278578371659143808343196643855303154319441358989307503782619446816818598034529603574348166293068615834402847372358747933383933313544594487674497633098,
  913098707402813270174624601534365106841547518015125297759950455265796902159685956194756065761376663277109794142764138252716081691163011496922534931623411448060432786955186523140938461281323214359719609286219859200841015605755602303846247915101706315810120292303570888549891083459950426713105452010444765753542614295604156518149258864397244453606491122193520158930685609811002148889640098541756295749335705146609083,
  745519645099752965883317901420867970129863439755703018527719983268876691302734143782393438358085746130950334056406056720296051010921600677395877856357360975387766742979212385441314016561668685432014245752359849037145796660441039990280105622866207478486859521674122512599846819777676059402783900653111849439559521947694230231917888046485559127848940266698155507293770738713390526141752391256990283893641646887448047,
  868016579638832067868885416305562830533696651188016247269848097214875674760989591671973350647455245280746294719159835919082669249752989908030729111378222618761560099631453249740799857999708650494528555514073498210307156232145592077469788839981063481132828782731965677841206144914923456540269296491320735626101213651474352127315516819802784269779623045225466836346267975153859401979046062119333432026339941406536157,
  387176370328855478766228145222134957274583969608509819634428253008144925350999760973827377047033285400096270575332968643344220254347913708918072863148347589746699406528111781986839756550482477394437129249128764871554017077872988084632821308546712719627613860042043530412035968755630100631127694006643954723513392330978634196944657313969393729198993520068658623859103642780504347468771935211517184969783414663527585,
  972092830047235914967348139850643680403415097557289519364903024350676731443478015618562338073134227346263017114770027686178991267821833505946360931447299022353049619523310134777375338409589712599342334282318801017686310817177823502068411217593891795246872242329837684045185851005824419930701400198061761786191937567895489767762082400633742246912343776179579048528060351348921387657415645933500054239843937822052365,
  662646730488171948462146686259515400757800969290112618794541961130104419303561534491434038991931127094699555926438601451333202097908034253054227594785396974711957423347993759253120611706882262203263774113030807585846826782104226818137473359365667843802696622846347029893973210548219432400440966574953304426834074922902378310775762368161158924766373606107480409614698796636348881086549221621175076957275181517878948,
  310435661441047719287759814062456619153316415386000364261532200354278106640650872288894465131124238511264742434963545210019465900654725534259931821995374759140210217135859492295467469058566087729154621507985441219878346220840354413011935818224204864333929717749736589492215085397032812921380982367797618532306302136292042269809212639520333964244175105333757339768184300391406979344971838018796396223197576601318280,
  264138950180484495532664395056674530163840914022524620535205301832394509468852145842987599076660580255376212920303094822947590673941038050287703627437840347644572451039930302333411127368297750976610784301054479014575611723170789082224662251336010043661956909591220156566894404072856766944958200499398093298210204694172598876595502371900079417756252183922142647369164693052058015747387325480770101959460197515806983,
  16271566700350806322866532840351073468231030286890856079447452791555569377915102980999190437838786832694]

private def model : ClippedChartReplay 128 404 34 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,2,0]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9740632669041/10000000000000:ℚ),(29781773131/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1331286496549/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(16813406583/250000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(314023840731/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8900357686857/10000000000000:ℚ),(740164576321/2500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1432814899023/2000000000000:ℚ),(263785128047/500000000000:ℚ),(269605132893/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1478167079879/2000000000000:ℚ),(252447082833/500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8434977075083/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(212914906823/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7166280495803/10000000000000:ℚ),(1001199995243/2500000000000:ℚ),(1481611486103/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1219888528027/5000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1187859282113/1250000000000:ℚ),(535576143447/2500000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4001079528149/5000000000000:ℚ),(6536494099/15625000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1651284166539/2000000000000:ℚ),(6536494099/15625000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8767101563343/10000000000000:ℚ),(784583284159/2500000000000:ℚ),(8949109631/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(287617124439/400000000000:ℚ),(131233723627/250000000000:ℚ),(2396562581/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(878282878959/1000000000000:ℚ),(77934087541/250000000000:ℚ),(1222161191/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4267577708579/5000000000000:ℚ),(77934087541/250000000000:ℚ),(278227402207/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6975342633667/10000000000000:ℚ),(131233723627/250000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4345930306757/5000000000000:ℚ),(740164576321/2500000000000:ℚ),(119525551559/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(112903933503/156250000000:ℚ),(252447082833/500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(206749835497/250000000000:ℚ),(1001199995243/2500000000000:ℚ),(188949281013/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1899800427299/2500000000000:ℚ),(1001199995243/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5751629049473/10000000000000:ℚ),(1138402250129/2500000000000:ℚ),(239316587437/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(740164576321/2500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1576848426359/2500000000000:ℚ),(252447082833/500000000000:ℚ),(648178300391/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8232759207267/10000000000000:ℚ),(1051754462197/2500000000000:ℚ),(847263196463/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1762598172413/2500000000000:ℚ),(1138402250129/2500000000000:ℚ),(104869027271/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(984200777371/1250000000000:ℚ),(1138402250129/2500000000000:ℚ),(249940626583/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(802323489079/2000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩],![⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(553604699439/5000000000000:ℚ),(553604699439/5000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(802323489079/2000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(802323489079/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 404 34 4 :=
  .split 1 false
  (.split 0 true
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1200735510766359470414081997648055449619146983891184025627259322109797750179807717645896243325201824552451002116980143439814810194828959642439703306274334650551729614068441608558726065712944757614675831354359626341957026385961255035154133592658176 (-152843767629271406966733/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 104006595871521973938342764577180863460275585460715759147049004565908779691958722072284834761069657164189725050914602984373609428866757770397931035567949687143559148087930204035210164533560052044363846545573970325750782800004795517559571649192194 (-154054789964003207124723/39370000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 307358036633950363834110218352919057201800478956527019079039861578191098939066558792564277682213926618973781661439353796788797171765683462463539697228414642662577203193247357672532941703426186175750400924053043179275890767741790491624382044655872 (-7643143576784443958534889/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 211617565388612180178465305508109566980572757471199769485209054547978231859491285898664229963239272799607588127965483796503956884474809133330481641078829279177390396267634895123195736854974612221450337153965374765170668906244456890779901483843842 (-1925613322387407322412817/492125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 565414128273038992081373047763857788209018969521543487297395527531772079032164583864018369596159971685273902240855973995152779133008924091306006314878658009607496634133975340514763832440722410171944384349591707194119284046845602358121213500637441 (-7654796217689268897120603/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 42407061789676178006542916352707282482915130774351747565269457604947030118349991411139634461979209726848367484533181989290838243062741164409152455110379896698226952387581513018133060137993275820356648420159800732444851954511514827403804134691073 (-3822651478708375402083501/984250000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 431458406764131284346545344124080844352951692050045019908486920124952771157374687682114968806384182036267744637173445111035235920508697224319038880913188746584602836905398324168170633258914047933852891610909653191108816002461852624687027387691272 (-385387457830059358456539/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 635450914601645200781258816285126752458259202431617731831927674849419242169868060468425912931062411122954831470034561338494991911099483228875237391426803319818955693934073770368451348811323382862407581600733700815279954945503011660093273267921162 (-7690943154360519816934899/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1058396740674889842314318921105457460097882488211837149503473197277681719711347876333089519837879817623641584274163665270376840357933389474654701943611983793126938820140058559833518369768008058581000100494036679390158262300140855163347995053347084 (-7666796777056838102453667/1968500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 670326635699323028110707300200873687088964605179095094969951556826179141018862872588531995381126245901026558944908182784192165067652583815259044074850026747654187148008916973798493634818833548134857188700411444505923412218366730083771029331300616 (-308129650102589318816547/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1122048851090150713762687244542453643733908355023828295091063873296681008284226734751236277977243709144883443798186275402130850449125334168574933554401428028178202877826009675013863183512933664739350655018403314141114285792438713207814957307818250 (-382907360299061475637629/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 926460698225065862674779533597862978201409024960640901140023272423763722583797877275733380036198935612987831869794002977314200027449945892845494946020874118017151948178127837704313439058331659780512862466643246120750813534613138039153422737899788 (-3839071890898048623800943/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1212665630464037157514190034872018221203236168020846622532088553703527770675519556139596319868277233512049578896802602229110208077863823173028943408058042986326234458452792224196548404743658560639571374900689936356226616573395857153590934093197442 (-768778635513254105119677/196850000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1598524663528750079752910655848922506247874014107226712356600100655852981859561934880794899994460745822343393356362081966464446746582968920258183327923823598069211095135048829615106811937237914537525277085052624805274616234547771691170206670573831 (-3854254959632802483830889/984250000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251518356674331655263420476738665893066322262032198384446059561776935190183612687474500191224973882275671645738502608046738363610226558132245244852831097429612111377788209509065864682275462594114662756101897220416085471288268461918009422732599425 (-1514471371588213904337021/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2648630170335607264057649518227855207688270001709879732949251860674582169575806382776758453898507714676729261926138892495887110467615668437616855947612607479857501700200229274203751880362148183650461726529287430753402480316738118911135363394998544 (-308425644474822404091099/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2960433141137639357945874522702129029053747480939330552206733763440711456811347749524352845277824273982155747124867375643561960608620651255429455839661142776541596081849171903734168495663528129416172703757099919505628569113554099005782527985668353 (-1539114116443074299965521/393700000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2966169691257495147642145728315079876837061872421533458282035526986079266957133973770715625135072117790735459912414127995202692159782218862118360451225216452288354626926540739178575904420414760663646002209926071298938929238371746787785171563020417 (-1505372274317123175819969/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3015845018295087114933164281040695275177477289340430646704516837902475654459633088191791392175158550690007469749698780453383688378231341479209822011268006494703794293834859404125066996171836142311420830959408444656848093175847155845491234855010576 (-3835947542923130667296907/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2500039199023782723093447862149423152634396839825692024358401019676995248448436026206219999695015032807173308776517739307181120338252785124112357417665791555141791624927740552733314692551677936876013200716929161771177518953631530350933165164777601 (-76000952354954647030563/19685000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2716172181576787237045963298555235340816781189662629660475944404575654020445326248241215275388768024070009743349335621799586340874051686253775565729999464686695472790480228414426839647909710490126499436012643242779362662260504447725038438176882817 (-7604635564386445285903863/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2598784079615898389505603971846366337428618041765629352139432518909050196320902263521117729292274022386934637050092028466260739148857240980264153604707001127192930793303419961725214536740498486151202211845915894036155515371134427428231649280647440 (-154211097146456670532587/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2066167023847392234525120520397657407040290694112413556942969110464032415618596636966439621051493652875530687522030304858898105295718346024691426939251549641608548292070472905785627384828891162971416255391073896953719389998629011865624577413972225 (-7710243615001638652223307/1968500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2421546406657824027370146055105750735337410556502920876213847693283326952353189778570150628674717899049236228954139194239782617628683265091761732417138671604530940596388853089877104140584990998685841635155701431015364720271517454204419950112309377 (-49062508504108907253003/12700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1341225026870754390423231695040521031860578063638685867637337821622155657044929217413020988681825220080795154051282729327507639401391079004405214290424170259521002181135172795828686841049010615592933079885449882261395889779767729574194805415600386 (-1907959424737389741960573/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2151401960212934192290229631611854146357827352246597114004729697651884588404981428763044485887655089920444521782896123251673903306113276660470983167946301795208863555191515318239092538995318862818177637722738190947814047024434230713442350876152080 (-7688341240476587998919217/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2175044811919004477281543310062905815423901714468744901580875103116905018098027619537470943545396824442795842426478706441912755388687709816469453905078653638215912838588311001550353992595634800480019764326697759567294862193707362869933142488322305 (-96130732112456722040949/24606250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2343982838568790543939470395112635477172865868085165204616978269954034603244254438741533608993289498676589806570759006008760336944384588190067949937309085901864503593671013004727836317870486078973441354863339166460110461697994106691973895980404993 (-3852997459197765417334521/984250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1570204798777436815999456972934507381496238522265079620658780481984017529709978133807803229223112258767374608471576629742323819909741561457712855270179599469944010531427167382765729410785552311497144659656270666144484757869822133851203914370117763 (-30596103308979101746029/7874000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1208412140523006533096901979455307744830009941281428410024520357922226258270267088178766261081932524098935428563391039887347259643772920513948949672568029101934578793751289887609193933511205687127384730892116009682337124295429248410486060821184788 (-7647153967001101203681891/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3106601148751847514106051622576272721837707963518113746736807329150522209515732910908241627842966571813341820840382162864104440441139788564963923726812864789291966370695512326885710859015920903585360807052497290641728837513934500974436771146403971 (-7676414534953966557351291/1968500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1702579497598605582281308491359407496064971112841508508158337744201207689992667748366136062711974985736569510220019245699379411651537553725223389953952768214018234245224408639890783064732377434987005780954827316582757061036313320440045811574292758 (-24043875157768643617869/6151562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1371844679381195661193181837408890024633225572553975760342110323078797853252815591930516033726782108660939073919392646232158081148440422559632227791639594048150966573170342737233327206417637539100063370105255741244614110288354983727268980754563351 (-476953630345698755178303/123031250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1881435049652319876333494318774403053184706484866919423720952928518000447931954798090635747346493220805588676531672053215131013753962852793846671592301205230632693212959965237937000448477272957302725933369347779971249897556155043260627109825335576 (-7704138486649425393029067/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230310811563182144360188507791758838521291713199895231067768942455845371089843619105875210756116692202814798814966889508357314216934940689525644808819742403369110710897011127234326033737804293794542745184515501815350226145995932170645343312916761 (-1926489170368431397984947/492125000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2433051049731434406114103574827462475794311285615965877489964399517138796737913010775640871352401052278558925631344100170391144417609640926894377514496895743758199825418801671015249730591282738805035904647366475353593577983473135773767298636964104 (-1925958753812245082510793/492125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1501863823963155124295342385626583024926829394721637425473619751942256022830262342632226595220167014092447790609122482876787234358258103706260642312078114310716490707538162412667015825603964787321872664622336415749190732296443208311008892208763144 (-961647893310430761973629/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352174951794967270126913258208634908567166964805274573380851138004124931174540018411961696238374673751440321154604096193831034751201406355400602323339188354698486212301252132655571818539883791650111293928142284487125597948460834400029844440113283 (-3844229143572016205588541/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1318462431210619003920950599905440439938923941255427211105054589904957825370091848253527990982417456683236890560076782986254258328191241049990814280118680614331052244634341463500141459724347560663711947504721560838763423043966753562144427276988682 (-7697678891635002844424163/1968500000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2534904631583566236947901053759293231544743317183336143787378925764909681174958134194300538231627331735384809249164421775849081461548504482937839593676933985191054786683618635020489617260602813753036724439861478840039078632558956910737314989437059 (-1526542288616501281348797/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2449889739694309494431043569760951940461631576193730022881303151181732794337469084729373373906180828045715108270247062090237106399976465616230691752953503870076783079889235979752284565292037974025940798122645727348230110462422857006874609255764096 (-95862913031701690846341/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1479861642417681739938781110336099471105886630630491219537518095359409138214274215896123355312169724713362115142139047385016526087910958058104529575611474698509345304385646743203024937291176650096685629291662709914127957787915531160152800130502937 (-1531219738194786936167889/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2562445614945870604009358114227060342021840044461081921570137396584904246274670595376792654194343964604662328562668611476303825750583646577297764204827764416956230931933912420890464133550339798105116634721021038001074261147205527834881773809012867 (-378256931057221862400117/98425000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2289521127421097430838830028109200017461133047346502895845261885840439013819921353204923218501409141973059588075924502333427972949916047601402184582522609903162889754946107103787635807875082753355201528176775979017551185733745877495658492888723587 (-3855318249872851190748567/984250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1714082317387019725922625333640513494808541098331674135900147828730801825036053361806556715113230263638380176674747311159073157652202736568285573206548812285037387057156183149962391411585616655363941672595247710961117673302805114966391427067273347 (-3832141576833329187754809/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1569414925583385981800260281371881927387711871309577696252166599338590578948868446515105782812280485993426901271138154353727075151640053369247490851793336702528619925521992541224010970745001002438852388450836616078658299836744314457150335116435585 (-1918142690020617200627901/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1951508900764277910927373615707119774539155858493716422944547694861093094864082790190791508834004460887729224492953526546337539588978339157625948208847074864035202159858656965465174035837585651005041975238602782008055109761944216087165917703762051 (-1509890674895601982074423/393700000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2208761314335684924236811764381137590671970119153060202566877411452545427894803036906151285128985578756172801880950926946714410391615988254222131578789418687173758615758556457978480688216046492852609034825584237400703811126430811957865186114597128 (-769871460916719488252907/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705257304472828559450926062378430462591656384199386680593324047943433420123952880253031892367481650356612998349559947805158590247562376863269349959411524800396019947779427257034981519819302469267458480990672073328210390951775782503628148536963201 (-7654730961879750265665819/1968500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1524578988161250863173458930112908156073939092829484015266305939377631431795632008511999560737917498977120870876278825876042972746177787260303748544234302705006897490876021948849405550677152125380349795380749562135655186280476151509045444648161544 (-3848942074289845241542383/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1979076686418970483861991338872606819149731810836920960068419335924116074927340246578382437106051254541901270634183682536988227674043637439892093413376405152291718731038609152842155382417745881376079986919164649888444127408458282644242410821325065 (-3852858105362602082645073/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1024570372301654936914503960456899234326023833825995004980888137032693214557227343269525167900174799908835875877706196728511344288993564099452740925711032329828750169720891647734943979055405757811609934122900918502801988826495004494601344584745226 (-7657928352215277213951639/1968500000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1328937100476731573303290891126134065730856851164009340917695822238569197833497906945976347376051776883990627574829807211861668973143982508547754620569362300229375461522470951377301341113699329604483854538686433139494738517837346629123701540999436 (-1519454437822684622253687/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2072933287305431591002728084457335183349198520997164198762441084781855914644007856805011215941647950531642525141430562202344888355229507108679199068352512979554286468311124762554300631789081706706838221581708482643179255960606295867107724692283663 (-29938525437768486218139/7689453125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1814801060485923844619685231856993835947084303496782515349732720933005757759143157235003402371874483022729067982346043438228635690507936161092650805710476066031422981195025381906422515946444915769052492142434350047191977027440467614098815382237466 (-1922011299617424521519871/492125000000000000000000:ℚ) true)))))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1682041153596599875190255029455965502845593462422293304501788638774958965904473860535716957301441728201481821417637963410546335448724636720055684683649375333290368904503326861663142511101860180712354293701253717562045479624220812690340090722705538 (-770465385594184014397557/196850000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1336672648392157084087192834598195805426854238455219616084684234222763438334554284764432623154547634475900150512241557083314848140351559833273316836978371527541674327908691083853877842287836708493943869751428666677349129935639408714514078873919618 (-3854421323476091415741489/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1314837193254436349779240398694262159657665221482561809390818755577781805588059330965107327933512561184659189499818643411676099420428025189441349204438588221493101921191867723482952252325537239901100617719285091726597193656335329967194140091138333 (-1926703022692834475887269/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 699859245575616615420980344085882695680927964320340334322351743488091828218545031834396838605150127235997094313173667833653393030031442851729706288365789535031858673087151594571767273514375018262525038574009262126735670612806613052689063665623326 (-3850381442496905128337781/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 915737020294974909351004473775581865978422348086713216555354581449735865157413393336807962422077147966034760042988750989952439488202592442336292414648260195085337406854712100448021062540947652925065860044245644177966226805233574377249621871251586 (-3839597506484111253527673/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 813205827523033187284523684936098186806217883991588916364735157606242939018843401821489037788744134722986412524706602092415712515974250530792113715105096150686711530078668098885891625250662185396935528164368998359202692425717408871549376539058460 (-3840585557410469457766197/984250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1105741179917288329180550509422504678088644068961323273652260730039392826992913458207590440349240177603971911726552369566202049229373573037727498528039532679871732551210044122527882625760035642480866718084349042121929077929798461394935027347001474 (-7704837870175959304782279/1968500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1330501270799869534582334592634588042610554459798608534887019734787099452751267953857102885578630706429349361272785408641652694714699684599002281570225482359134819663823906793569139561949832520063470774719803489514013238568503600739240895243596045 (-3839170971245923638292503/984250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1075982039878796574836680656972745370682784127914347479381513394582911717248413900209502653464073683834679458725802752169471878074381758444676860982473152524299666932055457593816213439860284064227903173516569793720969123738608769305070120289259805 (-1926350378096320611619113/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1391059578799862590489885599748236367025680961165887419079390024152844465189661240107480554914154919685712508124848467678872431049253227433041821629361715139606654928815434037024162865387705660102847146602047320760618476052901549070029595067769118 (-479544085226835826900659/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1318654449188740493951902886664408891841100026741983033154846614498252590210743181103878209676740802776368384964002247547760377857681498074256062260288997165070146942547401923842031122080033028038108752701494540132183151596621328020789284602962204 (-3823196080956962291327013/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1107802742442028297087594232838959415452629584251759543653594669397522895111870970060283700300775822385933115815412644341594974311322235276386609512070883475569483053227749690116473812914031930198591193798804592592287028138142869009524332818047245 (-248530748205957050235087/63500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1026527486631568299460063266781451548801821319060558214956946147991088733046204859965035916773778435119352569117854939661708740936456246821375758216338875346125972150457897332545563742683636349639516165581780143631287581367738177283950507516514434 (-767080859975218846166091/196850000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1868209694197987248989349664129098333908359500756540066917022484974240202317262076046484223539654043644018968240023839822378870918272941257463471894231552680298857823993222466303864016052858316185660142549636957912093508409434534656524094557212957 (-476566770830217400022259/123031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 696063348125043007310138298936740671384828668857729129147333557399775802860157316646919598757297415499652335567767157978092310943321458276170958575397159562883516512540695692705776248265506417446762692208795877948213359151142336086902149225079070 (-3836800404076955472072699/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2286037506630819680119449203948369198441433602098079981710331486835223420402520418541920413466218932178868168701739743302575347540358551376029228584088341256716234328492846427690794778435724629069046891081344597992035144261114642354061504481943835 (-7552433743368969445713939/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 235486582599841857283013357607598425569214300888338211174095718698474138885481265994575625324201982548107234066300156381923412682201731067239043168096061257562184046767431648215539311383061014593678686833064144741622535902424129404975538626752641 (-3829096744718135598612567/984250000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 595711996993230971977494466847431222031671396427592486311538802033253422306775428291320813770220365115732473214605121292081069291517118670212291260092162100178957449673773721736129925762445097287846431946644776593486981045691763546275777847095426 (-3817020190266141456987837/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1670443835541145023267922711387085764974730977821359319658743976920398413594701759338376957461501223175964569320280145539146346343099157434423448007651785551887388433320517902556777508943315804468426490661250313147520642326474897732137409247920411 (-7692428861954869443022017/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1231161790858247117747274197112962236092739872484669502243440613532573525591453901915237455359516827535123659164585127306539276127361832243558073681743500960331791775110053639846969075540159574457187545711915568193662847056377373480747696967221532 (-3829027327366377618800757/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 515412485279138506080091165436572518188327078407342808975709073548406256638015844261430505202368156358397126534393861350685750247004794438696179596488889512621868846353458915485916460399821243956404681530203148383582865705646697501337822220472449 (-7694998102206510556868361/1968500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 506269830036787511157399884958118672426703151556486475693284640942314327825157910024291373445875123735245699263796220938027034015666560043132003214192262185513230529564895881774400552786117764121271952347406979977045347253761243651298756950475015 (-1918102981356957494299887/492125000000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (127/40:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤404) (j : Fin n) :
    Fin 404 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩


private def directSupportCaps : Array ℕ := #[23170330763517130492132, 50743011773379775162708, 8723058630811448737319, 75058805684165578647626, 139967547327544276549793, 281769108758246199974172, 13070270089423151443084, 42947641128703050512844, 24863311555474013211178, 22438213236218193243279, 24667675148433358023235, 265623263617483382, 870587356108839268124339, 46292176325156379886171, 132112954858095883513, 50885559733773962507058, 65992128057686919779649, 15400600253168401713506, 1387144662290222112356900, 10021986944498266667904, 635245382236747425909957, 504009012892457716680605, 116292688513990973461262, 31171414938628169911140, 66408495035786828654724, 66315144234593811210172, 1287368259137518372841650, 804459343872695414291320, 4674322511500880713869, 13788923607048800287374, 489048647847676299038153, 3916001354254498403645, 14924138905790486106604, 48850545363004379444305, 55310850789201812779, 109180550159959991058894, 1063465904739280567883, 1473260908205717797024174, 162519970811835572028191, 101399410760763623326590, 15099798458518268812067, 73316777338837326114635, 29630017304748221514874, 76886299879076694549160, 93874562147182862227820, 312745245426135397826897, 5289678088545687499315, 301202285478696116561775, 74175276915035400139849, 1231520234864971884708492, 18488423179302960977, 714923162124407259613, 394295093787953314529107, 113604760191330786041974, 290280606081392641749407, 328806396628809570844676, 12936116690074828277623, 240851320069895982287843, 635588286292147730255647, 4469466003498758953427, 869810099995656277871303, 477335327219224837173637, 144549299108388971802258, 284223732878296365450199, 55127424197134339492, 243305635771663079301, 107917293951572125787152, 569973356468660218140760, 102586814319772100921577, 179662514531314972984577, 159248078797213998992088, 216818994947263053738310, 21512362918878889868664, 127573785358989323677191, 256470983845962943551250, 212506628791384253117549, 252295938595810010936840, 249697571252669174244494, 240126341207749353335225, 307013640287350857934922, 82183254336092339773449, 137395126501242744288890, 354166299277405979244785, 345118200128793708116957, 140129622123499186607794, 355605091271746523776809, 153404234196709693784729, 339951587771040839093221, 90240223448398699842882, 124241020504121967130861, 156745112858239789166711, 508284639423628134370556, 302469280994516066990806, 291636838100861164980462, 263407175518149260143695, 32595073329778183248487, 50998907270397567949308, 128985681743301338455137, 435510351772740806306404, 81728023759379701577246, 74469110591123520995641, 63950659183927118979196, 218342753847743605935702, 215169932251486642580802, 503762818456077980085449, 471494653226783177343256, 34962056839208611739838, 556623016916748892508643, 3956983665474256678628, 553982070284753123376498, 589829426039031471324558, 365742964245491661935892, 387484469757946436036100, 394480955894976534193123, 20730658801910292758148, 473182557437235014730467, 56058737517657614145716, 16919676775658911147665, 494605171939761521448986, 705967603985732697381719, 4323935676453760574979, 91557587041979187599913, 36310685969600137434, 665138330421712885737372, 402449210796637045782036, 718388009392820205937233, 714744596237125506803592, 434588446916013810092472, 608455231907719107034215, 32627823124328122777389, 490648318327459620992169, 21031864870868497957311, 376628777035877773128052, 557057505394591760949540, 457938430151856678687476, 448014135162847393555885, 59255770523635918575842, 522759776303480221406455, 126848579403136052272294, 29763822509794647934367, 103674432022273136582076, 11715729305988142173705, 59692871986198660820810, 682809391420586889464315, 77870086889666466304919, 347867294772016852095454, 460134655072979200426372, 114098248440516756010176, 70265848387756573807782, 274743686856169716875649, 328990565020799603687453, 132327028183394150417963, 114175288009593081653041, 829602780342221482820252, 269168836722182729874335, 22348215908924130822950, 239970649386663852627931, 814758212896729864851111, 41873107155112343658018, 95196560907055216574317, 4003818265492615193, 21135649525040557213737, 959132915539591870483758, 260374369600662388976810, 426066934100113174390370, 454242425971025979996844, 501912136921836802801677, 158699908729870560870175, 52105191223968115629152, 119349419335541898124784, 357513446720161701067646, 653285577230276888629973, 122166357276174862496714, 418771534876902718910161, 55614073369533903573582, 78084287536631938151460, 1167017145663379619184676, 67208346782771189823571, 436417845180981581729680, 315899224305001453083333, 410439299196496095208882, 430591466448550051624031, 95050563131339507977876, 417414213058311445915814, 133708372166175741453653, 442772136232726713813753, 388077359975082777525878, 452526302928048883291262, 302334759829735649012894, 434231483226107466935646, 414437702954195834723587, 51629358358923784272268, 46538903922966253038899, 389513612120159786400660, 390758983137892148879801, 43639126499936800879642, 577832233209223223001730, 476463015612802733832557, 53951847337656305786695, 55763212970287013747523, 97793293051108044156489, 41733240344877569923086, 357218669367419774422041, 185104838225584768172081, 399494282833101504402796, 429753157965889745704942, 7755456083774405742192, 440279087839262712105823, 15339337817161507779974, 15928966881391993649139, 684375978644634909372903, 382186066490697393475673, 140122939343733460889966, 394265522282927327865435, 214339396341721051108199, 189695140926266184966941, 386650944219586230220940, 311068699297640883229045, 105433181163242234261933, 144669629100515826895555, 134639914311877326969738, 162719047059499202562034, 43325073858588466750604, 52329545525853929295721, 79965253728205595618779, 433181703236150334270870, 399386331837511094746657, 428649731178779780242603, 157477974285343795785431, 231341709203319658478669, 196155752046588671862128, 100011928410501364431896, 422994741162749121784826, 685770617250667995291925, 16072595468844337688280, 25057428521944986062611, 16187023033572513766043, 38880542977200630593505, 662752269367647255348721, 414374887482123997531104, 8025704537162835728, 820967488240654440736633, 623433308010297220, 798865839147268553882657, 470078632116105982372979, 63370820947046466513080, 165906173303273560211937, 573481846321068150693866, 476811027433023698524496, 47223291403933730429955, 557718346904968789656846, 461991086220287514941724, 996591713381647386660442, 59997320724070745123704, 728676356259130026167869, 699287552432005511084482, 567442313007660442186941, 85482306831490114430655, 563577809276112349811996, 33883637592474725173455, 96734648531005812659929, 30380798510397188344416, 24589962521599666702023, 222816304560680992166749, 18205211318409448234324, 548512548053947686216743, 219264982116340012958393, 307676191881681120002660, 350678882546672085261417, 444288992939700214544163, 528393355145937600817113, 509748967100769833619155, 18337687282901480638062, 736859630486675753466963, 607909838995133833658075, 554933294043706835177517, 19434314265422465157905, 23620085366030675076255, 607050372327527166511733, 6180781494753387731785, 9894250812804830787379, 428270103836044068080308, 458481727108210554663875, 540901284564254607412259, 833453537884850658075890, 44556439036051736100422, 394942602213849936436304, 631111303668989944844297, 21504350523112730357528, 680677056679521599735123, 762086201107480430062967, 783541295780970378596023, 1255797051258133101762, 620619772231124986870307, 631762884678756937088425, 29372859262498343262841, 652108328640280426609353, 750000143363428804516707, 12138799593450614297783, 752307535550848257080115, 310640965197745933951518, 464692768486957892952611, 505520465370625125524447, 190579331317274034037766, 83177390508496741372904, 396404587459330917237905, 33432466875512227971114, 27904334421377380197988, 141536231741189176184225, 176325673480833376017112, 877851013735529496707248, 489319720697035891313107, 476294896224138088924689, 479375286248286114569906, 330217158203337835847208, 110518221349456181226955, 258016341322474802503815, 80305859502514156634098, 297780388567401592121390, 497463579922030639546407, 13099759644075404422977, 194413337734889454647385, 730598258948094973595524, 426672506260785436093836, 175426596356725503244638, 492264480820399372879144, 856555920049379159192655, 146577957331889076893511, 186802684769116751550342, 225820061484882586126546, 859887697307972446116901, 544642767452297107141242, 455984364866465010514457, 355653649921061604149, 409415598161193120710018, 423854920099183623932163, 418732507897298656763117, 532264857631721305442632, 151233813727874815785478, 754367006931028972103001, 853995227268803894245686, 502635351691174006965411, 217420173878107073454457, 209659147760382133666029, 254783900639362396717109, 224260475413581359494358, 550840747355798057006278, 101151158231292311568771, 168308402328936629964744, 219433877776110468900677, 602553528116897586209297, 820266252954342023426724, 853922593263200970174827, 206786904725060564961864, 101134168970372274216601, 444981070722876456599713, 840030480507209531241984, 232721486062549451697655, 220010933496012229979655, 496331798707658154948295, 130736636376032474771524, 599725366139614180411996, 106853658676621297676461, 465804445876703091945306, 290166081246007880919700, 130307164065814848496596, 586071308420524642648562, 44536091175971400835231, 52406690262204263833423, 477040512610208809356908, 502962403530418997272004, 279196016063103899710435, 487961048167774878632517, 94527020059403472601734, 156397266228655690846273, 561176832896983339096712, 557347962580677484701537, 564356176110720158869698, 153311568808022389037121, 19218494182910978960509, 629390334832640595924901, 570857305195761991441063, 947331443832908894689140, 647207873804588326341699, 119756627195823157827421, 460684808171673647594643, 632435460349551037122484, 550040736686405331191764, 621203475182738119884472, 600606208102750324390160, 1613166673276225369514, 164734022049324267627669, 160275206290967249664120, 268084705566092611909224, 237245867593629076008646, 41740823419227692603440, 231804726986607939649696, 906651298950296870326133, 1297804765439807112530, 795436726316841145566583, 792563729579473929621384, 108425082541411972035429, 145788892677512153461443, 197622692913204219291471]

private def directSupportCoeff (j : Fin 404) (i : Fin 3) : ℤ :=
  let word := supportWords[j.val/16]! >>> (86*(j.val%16))
  (((word >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def directSupportUpper (j : Fin 404) (i : Fin 3) : ℕ :=
  (directSupportCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev directSupportValid (j : Fin 404) : Prop :=
  (∀ i : Fin 3, (directSupportCoeff j i).natAbs ≤ 100000000 ∧
    (directSupportCoeff j i).natAbs^16 ≤ (100000000:ℕ)^5 * (directSupportUpper j i)^11) ∧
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

private theorem supportThrough404 : ∀ j : Fin 20,directSupportValid (supportIndex 384 (by decide) j) := by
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
  by_cases h404 : j.val<404
  · let offset : Fin 20 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough404 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 404 34 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1200735510766359470414081997648055449619146983891184025627259322109797750179807717645896243325201824552451002116980143439814810194828959642439703306274334650551729614068441608558726065712944757614675831354359626341957026385961255035154133592658176 (-152843767629271406966733/39370000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 104006595871521973938342764577180863460275585460715759147049004565908779691958722072284834761069657164189725050914602984373609428866757770397931035567949687143559148087930204035210164533560052044363846545573970325750782800004795517559571649192194 (-154054789964003207124723/39370000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 307358036633950363834110218352919057201800478956527019079039861578191098939066558792564277682213926618973781661439353796788797171765683462463539697228414642662577203193247357672532941703426186175750400924053043179275890767741790491624382044655872 (-7643143576784443958534889/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 211617565388612180178465305508109566980572757471199769485209054547978231859491285898664229963239272799607588127965483796503956884474809133330481641078829279177390396267634895123195736854974612221450337153965374765170668906244456890779901483843842 (-1925613322387407322412817/492125000000000000000000:ℚ) true)))

private theorem packedTree0OK : packedTree0.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 565414128273038992081373047763857788209018969521543487297395527531772079032164583864018369596159971685273902240855973995152779133008924091306006314878658009607496634133975340514763832440722410171944384349591707194119284046845602358121213500637441 (-7654796217689268897120603/1968500000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 404 34 4 :=
  .split 1 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 42407061789676178006542916352707282482915130774351747565269457604947030118349991411139634461979209726848367484533181989290838243062741164409152455110379896698226952387581513018133060137993275820356648420159800732444851954511514827403804134691073 (-3822651478708375402083501/984250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 404 34 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 431458406764131284346545344124080844352951692050045019908486920124952771157374687682114968806384182036267744637173445111035235920508697224319038880913188746584602836905398324168170633258914047933852891610909653191108816002461852624687027387691272 (-385387457830059358456539/98425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 635450914601645200781258816285126752458259202431617731831927674849419242169868060468425912931062411122954831470034561338494991911099483228875237391426803319818955693934073770368451348811323382862407581600733700815279954945503011660093273267921162 (-7690943154360519816934899/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1058396740674889842314318921105457460097882488211837149503473197277681719711347876333089519837879817623641584274163665270376840357933389474654701943611983793126938820140058559833518369768008058581000100494036679390158262300140855163347995053347084 (-7666796777056838102453667/1968500000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 404 34 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 670326635699323028110707300200873687088964605179095094969951556826179141018862872588531995381126245901026558944908182784192165067652583815259044074850026747654187148008916973798493634818833548134857188700411444505923412218366730083771029331300616 (-308129650102589318816547/78740000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1122048851090150713762687244542453643733908355023828295091063873296681008284226734751236277977243709144883443798186275402130850449125334168574933554401428028178202877826009675013863183512933664739350655018403314141114285792438713207814957307818250 (-382907360299061475637629/98425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 926460698225065862674779533597862978201409024960640901140023272423763722583797877275733380036198935612987831869794002977314200027449945892845494946020874118017151948178127837704313439058331659780512862466643246120750813534613138039153422737899788 (-3839071890898048623800943/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1212665630464037157514190034872018221203236168020846622532088553703527770675519556139596319868277233512049578896802602229110208077863823173028943408058042986326234458452792224196548404743658560639571374900689936356226616573395857153590934093197442 (-768778635513254105119677/196850000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 404 34 4 :=
  .split 0 false packedTree4 packedTree7

private theorem packedTree8OK : packedTree8.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 1598524663528750079752910655848922506247874014107226712356600100655852981859561934880794899994460745822343393356362081966464446746582968920258183327923823598069211095135048829615106811937237914537525277085052624805274616234547771691170206670573831 (-3854254959632802483830889/984250000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 404 34 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251518356674331655263420476738665893066322262032198384446059561776935190183612687474500191224973882275671645738502608046738363610226558132245244852831097429612111377788209509065864682275462594114662756101897220416085471288268461918009422732599425 (-1514471371588213904337021/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2648630170335607264057649518227855207688270001709879732949251860674582169575806382776758453898507714676729261926138892495887110467615668437616855947612607479857501700200229274203751880362148183650461726529287430753402480316738118911135363394998544 (-308425644474822404091099/78740000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2960433141137639357945874522702129029053747480939330552206733763440711456811347749524352845277824273982155747124867375643561960608620651255429455839661142776541596081849171903734168495663528129416172703757099919505628569113554099005782527985668353 (-1539114116443074299965521/393700000000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2966169691257495147642145728315079876837061872421533458282035526986079266957133973770715625135072117790735459912414127995202692159782218862118360451225216452288354626926540739178575904420414760663646002209926071298938929238371746787785171563020417 (-1505372274317123175819969/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3015845018295087114933164281040695275177477289340430646704516837902475654459633088191791392175158550690007469749698780453383688378231341479209822011268006494703794293834859404125066996171836142311420830959408444656848093175847155845491234855010576 (-3835947542923130667296907/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2500039199023782723093447862149423152634396839825692024358401019676995248448436026206219999695015032807173308776517739307181120338252785124112357417665791555141791624927740552733314692551677936876013200716929161771177518953631530350933165164777601 (-76000952354954647030563/19685000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 404 34 4 :=
  .split 2 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2716172181576787237045963298555235340816781189662629660475944404575654020445326248241215275388768024070009743349335621799586340874051686253775565729999464686695472790480228414426839647909710490126499436012643242779362662260504447725038438176882817 (-7604635564386445285903863/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2598784079615898389505603971846366337428618041765629352139432518909050196320902263521117729292274022386934637050092028466260739148857240980264153604707001127192930793303419961725214536740498486151202211845915894036155515371134427428231649280647440 (-154211097146456670532587/39370000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2066167023847392234525120520397657407040290694112413556942969110464032415618596636966439621051493652875530687522030304858898105295718346024691426939251549641608548292070472905785627384828891162971416255391073896953719389998629011865624577413972225 (-7710243615001638652223307/1968500000000000000000000:ℚ) true))

private theorem packedTree14OK : packedTree14.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2421546406657824027370146055105750735337410556502920876213847693283326952353189778570150628674717899049236228954139194239782617628683265091761732417138671604530940596388853089877104140584990998685841635155701431015364720271517454204419950112309377 (-49062508504108907253003/12700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1341225026870754390423231695040521031860578063638685867637337821622155657044929217413020988681825220080795154051282729327507639401391079004405214290424170259521002181135172795828686841049010615592933079885449882261395889779767729574194805415600386 (-1907959424737389741960573/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2151401960212934192290229631611854146357827352246597114004729697651884588404981428763044485887655089920444521782896123251673903306113276660470983167946301795208863555191515318239092538995318862818177637722738190947814047024434230713442350876152080 (-7688341240476587998919217/1968500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2175044811919004477281543310062905815423901714468744901580875103116905018098027619537470943545396824442795842426478706441912755388687709816469453905078653638215912838588311001550353992595634800480019764326697759567294862193707362869933142488322305 (-96130732112456722040949/24606250000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 404 34 4 :=
  .split 2 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree13 packedTree16

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 2343982838568790543939470395112635477172865868085165204616978269954034603244254438741533608993289498676589806570759006008760336944384588190067949937309085901864503593671013004727836317870486078973441354863339166460110461697994106691973895980404993 (-3852997459197765417334521/984250000000000000000000:ℚ) true)

private theorem packedTree18OK : packedTree18.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 404 34 4 :=
  .split 1 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 404 34 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1570204798777436815999456972934507381496238522265079620658780481984017529709978133807803229223112258767374608471576629742323819909741561457712855270179599469944010531427167382765729410785552311497144659656270666144484757869822133851203914370117763 (-30596103308979101746029/7874000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1208412140523006533096901979455307744830009941281428410024520357922226258270267088178766261081932524098935428563391039887347259643772920513948949672568029101934578793751289887609193933511205687127384730892116009682337124295429248410486060821184788 (-7647153967001101203681891/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3106601148751847514106051622576272721837707963518113746736807329150522209515732910908241627842966571813341820840382162864104440441139788564963923726812864789291966370695512326885710859015920903585360807052497290641728837513934500974436771146403971 (-7676414534953966557351291/1968500000000000000000000:ℚ) true))

private theorem packedTree20OK : packedTree20.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1702579497598605582281308491359407496064971112841508508158337744201207689992667748366136062711974985736569510220019245699379411651537553725223389953952768214018234245224408639890783064732377434987005780954827316582757061036313320440045811574292758 (-24043875157768643617869/6151562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1371844679381195661193181837408890024633225572553975760342110323078797853252815591930516033726782108660939073919392646232158081148440422559632227791639594048150966573170342737233327206417637539100063370105255741244614110288354983727268980754563351 (-476953630345698755178303/123031250000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1881435049652319876333494318774403053184706484866919423720952928518000447931954798090635747346493220805588676531672053215131013753962852793846671592301205230632693212959965237937000448477272957302725933369347779971249897556155043260627109825335576 (-7704138486649425393029067/1968500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1230310811563182144360188507791758838521291713199895231067768942455845371089843619105875210756116692202814798814966889508357314216934940689525644808819742403369110710897011127234326033737804293794542745184515501815350226145995932170645343312916761 (-1926489170368431397984947/492125000000000000000000:ℚ) true)))

private theorem packedTree21OK : packedTree21.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 404 34 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 404 34 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2433051049731434406114103574827462475794311285615965877489964399517138796737913010775640871352401052278558925631344100170391144417609640926894377514496895743758199825418801671015249730591282738805035904647366475353593577983473135773767298636964104 (-1925958753812245082510793/492125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1501863823963155124295342385626583024926829394721637425473619751942256022830262342632226595220167014092447790609122482876787234358258103706260642312078114310716490707538162412667015825603964787321872664622336415749190732296443208311008892208763144 (-961647893310430761973629/246062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3352174951794967270126913258208634908567166964805274573380851138004124931174540018411961696238374673751440321154604096193831034751201406355400602323339188354698486212301252132655571818539883791650111293928142284487125597948460834400029844440113283 (-3844229143572016205588541/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1318462431210619003920950599905440439938923941255427211105054589904957825370091848253527990982417456683236890560076782986254258328191241049990814280118680614331052244634341463500141459724347560663711947504721560838763423043966753562144427276988682 (-7697678891635002844424163/1968500000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 404 34 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2534904631583566236947901053759293231544743317183336143787378925764909681174958134194300538231627331735384809249164421775849081461548504482937839593676933985191054786683618635020489617260602813753036724439861478840039078632558956910737314989437059 (-1526542288616501281348797/393700000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2449889739694309494431043569760951940461631576193730022881303151181732794337469084729373373906180828045715108270247062090237106399976465616230691752953503870076783079889235979752284565292037974025940798122645727348230110462422857006874609255764096 (-95862913031701690846341/24606250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1479861642417681739938781110336099471105886630630491219537518095359409138214274215896123355312169724713362115142139047385016526087910958058104529575611474698509345304385646743203024937291176650096685629291662709914127957787915531160152800130502937 (-1531219738194786936167889/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2562445614945870604009358114227060342021840044461081921570137396584904246274670595376792654194343964604662328562668611476303825750583646577297764204827764416956230931933912420890464133550339798105116634721021038001074261147205527834881773809012867 (-378256931057221862400117/98425000000000000000000:ℚ) true)))

private theorem packedTree25OK : packedTree25.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 404 34 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2289521127421097430838830028109200017461133047346502895845261885840439013819921353204923218501409141973059588075924502333427972949916047601402184582522609903162889754946107103787635807875082753355201528176775979017551185733745877495658492888723587 (-3855318249872851190748567/984250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1714082317387019725922625333640513494808541098331674135900147828730801825036053361806556715113230263638380176674747311159073157652202736568285573206548812285037387057156183149962391411585616655363941672595247710961117673302805114966391427067273347 (-3832141576833329187754809/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1569414925583385981800260281371881927387711871309577696252166599338590578948868446515105782812280485993426901271138154353727075151640053369247490851793336702528619925521992541224010970745001002438852388450836616078658299836744314457150335116435585 (-1918142690020617200627901/492125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1951508900764277910927373615707119774539155858493716422944547694861093094864082790190791508834004460887729224492953526546337539588978339157625948208847074864035202159858656965465174035837585651005041975238602782008055109761944216087165917703762051 (-1509890674895601982074423/393700000000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 404 34 4 :=
  .split 1 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 404 34 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2208761314335684924236811764381137590671970119153060202566877411452545427894803036906151285128985578756172801880950926946714410391615988254222131578789418687173758615758556457978480688216046492852609034825584237400703811126430811957865186114597128 (-769871460916719488252907/196850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1705257304472828559450926062378430462591656384199386680593324047943433420123952880253031892367481650356612998349559947805158590247562376863269349959411524800396019947779427257034981519819302469267458480990672073328210390951775782503628148536963201 (-7654730961879750265665819/1968500000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 404 34 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1524578988161250863173458930112908156073939092829484015266305939377631431795632008511999560737917498977120870876278825876042972746177787260303748544234302705006897490876021948849405550677152125380349795380749562135655186280476151509045444648161544 (-3848942074289845241542383/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1979076686418970483861991338872606819149731810836920960068419335924116074927340246578382437106051254541901270634183682536988227674043637439892093413376405152291718731038609152842155382417745881376079986919164649888444127408458282644242410821325065 (-3852858105362602082645073/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1024570372301654936914503960456899234326023833825995004980888137032693214557227343269525167900174799908835875877706196728511344288993564099452740925711032329828750169720891647734943979055405757811609934122900918502801988826495004494601344584745226 (-7657928352215277213951639/1968500000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 404 34 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1328937100476731573303290891126134065730856851164009340917695822238569197833497906945976347376051776883990627574829807211861668973143982508547754620569362300229375461522470951377301341113699329604483854538686433139494738517837346629123701540999436 (-1519454437822684622253687/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2072933287305431591002728084457335183349198520997164198762441084781855914644007856805011215941647950531642525141430562202344888355229507108679199068352512979554286468311124762554300631789081706706838221581708482643179255960606295867107724692283663 (-29938525437768486218139/7689453125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1814801060485923844619685231856993835947084303496782515349732720933005757759143157235003402371874483022729067982346043438228635690507936161092650805710476066031422981195025381906422515946444915769052492142434350047191977027440467614098815382237466 (-1922011299617424521519871/492125000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 404 34 4 :=
  .split 1 true packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 404 34 4 :=
  .split 2 true packedTree28 packedTree33

private theorem packedTree34OK : packedTree34.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 404 34 4 :=
  .split 0 false packedTree19 packedTree34

private theorem packedTree35OK : packedTree35.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 1682041153596599875190255029455965502845593462422293304501788638774958965904473860535716957301441728201481821417637963410546335448724636720055684683649375333290368904503326861663142511101860180712354293701253717562045479624220812690340090722705538 (-770465385594184014397557/196850000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 404 34 4 :=
  .split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1336672648392157084087192834598195805426854238455219616084684234222763438334554284764432623154547634475900150512241557083314848140351559833273316836978371527541674327908691083853877842287836708493943869751428666677349129935639408714514078873919618 (-3854421323476091415741489/984250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1314837193254436349779240398694262159657665221482561809390818755577781805588059330965107327933512561184659189499818643411676099420428025189441349204438588221493101921191867723482952252325537239901100617719285091726597193656335329967194140091138333 (-1926703022692834475887269/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 699859245575616615420980344085882695680927964320340334322351743488091828218545031834396838605150127235997094313173667833653393030031442851729706288365789535031858673087151594571767273514375018262525038574009262126735670612806613052689063665623326 (-3850381442496905128337781/984250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 915737020294974909351004473775581865978422348086713216555354581449735865157413393336807962422077147966034760042988750989952439488202592442336292414648260195085337406854712100448021062540947652925065860044245644177966226805233574377249621871251586 (-3839597506484111253527673/984250000000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 813205827523033187284523684936098186806217883991588916364735157606242939018843401821489037788744134722986412524706602092415712515974250530792113715105096150686711530078668098885891625250662185396935528164368998359202692425717408871549376539058460 (-3840585557410469457766197/984250000000000000000000:ℚ) true)

private theorem packedTree38OK : packedTree38.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 404 34 4 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 404 34 4 :=
  .split 0 false packedTree36 packedTree39

private theorem packedTree40OK : packedTree40.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 1105741179917288329180550509422504678088644068961323273652260730039392826992913458207590440349240177603971911726552369566202049229373573037727498528039532679871732551210044122527882625760035642480866718084349042121929077929798461394935027347001474 (-7704837870175959304782279/1968500000000000000000000:ℚ) true)

private theorem packedTree41OK : packedTree41.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 1330501270799869534582334592634588042610554459798608534887019734787099452751267953857102885578630706429349361272785408641652694714699684599002281570225482359134819663823906793569139561949832520063470774719803489514013238568503600739240895243596045 (-3839170971245923638292503/984250000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1075982039878796574836680656972745370682784127914347479381513394582911717248413900209502653464073683834679458725802752169471878074381758444676860982473152524299666932055457593816213439860284064227903173516569793720969123738608769305070120289259805 (-1926350378096320611619113/492125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1391059578799862590489885599748236367025680961165887419079390024152844465189661240107480554914154919685712508124848467678872431049253227433041821629361715139606654928815434037024162865387705660102847146602047320760618476052901549070029595067769118 (-479544085226835826900659/123031250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1318654449188740493951902886664408891841100026741983033154846614498252590210743181103878209676740802776368384964002247547760377857681498074256062260288997165070146942547401923842031122080033028038108752701494540132183151596621328020789284602962204 (-3823196080956962291327013/984250000000000000000000:ℚ) true)))

private theorem packedTree42OK : packedTree42.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 1107802742442028297087594232838959415452629584251759543653594669397522895111870970060283700300775822385933115815412644341594974311322235276386609512070883475569483053227749690116473812914031930198591193798804592592287028138142869009524332818047245 (-248530748205957050235087/63500000000000000000000:ℚ) true)

private theorem packedTree43OK : packedTree43.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 404 34 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 404 34 4 :=
  .split 0 false packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree40 packedTree45

private theorem packedTree46OK : packedTree46.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree45OK⟩

private def packedTree47 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 1026527486631568299460063266781451548801821319060558214956946147991088733046204859965035916773778435119352569117854939661708740936456246821375758216338875346125972150457897332545563742683636349639516165581780143631287581367738177283950507516514434 (-767080859975218846166091/196850000000000000000000:ℚ) true)

private theorem packedTree47OK : packedTree47.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 404 34 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1868209694197987248989349664129098333908359500756540066917022484974240202317262076046484223539654043644018968240023839822378870918272941257463471894231552680298857823993222466303864016052858316185660142549636957912093508409434534656524094557212957 (-476566770830217400022259/123031250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 696063348125043007310138298936740671384828668857729129147333557399775802860157316646919598757297415499652335567767157978092310943321458276170958575397159562883516512540695692705776248265506417446762692208795877948213359151142336086902149225079070 (-3836800404076955472072699/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2286037506630819680119449203948369198441433602098079981710331486835223420402520418541920413466218932178868168701739743302575347540358551376029228584088341256716234328492846427690794778435724629069046891081344597992035144261114642354061504481943835 (-7552433743368969445713939/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 235486582599841857283013357607598425569214300888338211174095718698474138885481265994575625324201982548107234066300156381923412682201731067239043168096061257562184046767431648215539311383061014593678686833064144741622535902424129404975538626752641 (-3829096744718135598612567/984250000000000000000000:ℚ) true))

private theorem packedTree48OK : packedTree48.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 404 34 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 595711996993230971977494466847431222031671396427592486311538802033253422306775428291320813770220365115732473214605121292081069291517118670212291260092162100178957449673773721736129925762445097287846431946644776593486981045691763546275777847095426 (-3817020190266141456987837/984250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1670443835541145023267922711387085764974730977821359319658743976920398413594701759338376957461501223175964569320280145539146346343099157434423448007651785551887388433320517902556777508943315804468426490661250313147520642326474897732137409247920411 (-7692428861954869443022017/1968500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1231161790858247117747274197112962236092739872484669502243440613532573525591453901915237455359516827535123659164585127306539276127361832243558073681743500960331791775110053639846969075540159574457187545711915568193662847056377373480747696967221532 (-3829027327366377618800757/984250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 515412485279138506080091165436572518188327078407342808975709073548406256638015844261430505202368156358397126534393861350685750247004794438696179596488889512621868846353458915485916460399821243956404681530203148383582865705646697501337822220472449 (-7694998102206510556868361/1968500000000000000000000:ℚ) true))

private theorem packedTree49OK : packedTree49.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree50 : ClippedChartTree 404 34 4 :=
  .split 2 false packedTree48 packedTree49

private theorem packedTree50OK : packedTree50.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree48OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 404 34 4 :=
  .split 0 false packedTree47 packedTree50

private theorem packedTree51OK : packedTree51.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 404 34 4 :=
  .leaf (decodeClippedLeaf 16 506269830036787511157399884958118672426703151556486475693284640942314327825157910024291373445875123735245699263796220938027034015666560043132003214192262185513230529564895881774400552786117764121271952347406979977045347253761243651298756950475015 (-1918102981356957494299887/492125000000000000000000:ℚ) true)

private theorem packedTree52OK : packedTree52.checkList model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 404 34 4 :=
  .split 2 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 404 34 4 :=
  .split 1 true packedTree46 packedTree53

private theorem packedTree54OK : packedTree54.checkList model (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 404 34 4 :=
  .split 0 true packedTree35 packedTree54

private theorem packedTree55OK : packedTree55.checkList model ((tailRatioRanges (1:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 404 34 4 :=
  .split 1 false packedTree10 packedTree55

private theorem packedTree56OK : packedTree56.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree55OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree56 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree56OK

private theorem numeric310Collision205S7Grouped4Support16Direct (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold model p (127/40:ℚ) X := by
    refine ⟨chart, by norm_num, by simpa using hL, cap_checked, mainPos, bank, ?_, ?_⟩
    · simp only [model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := support_checked j
      have power (i : Fin 3) :
          (directSupportCoeff j i).natAbs^16 * (100000000:ℕ)^11 ≤
            (directSupportUpper j i)^11 * (100000000:ℕ)^16 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^11) (h.1 i).2
        convert H using 1
        rw [show (16:ℕ)=5+11 from rfl, pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (16/5:ℝ)) (m := 16) (n := 11) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (directSupportCoeff j) (directSupportUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((directSupportCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using bound
  exact tree.sound_of_rows hCore ranges tree_checked




private theorem physical310Collision205S7Grouped4Support16Direct (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision205S7Grouped4Support16Direct p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (((⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩ : ChartParameters)).k:ℝ) (((⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩ : ChartParameters)).A:ℝ)
      (((⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩ : ChartParameters)).d:ℝ) X (![![0,1,2],![0,2,1],![1,2,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Collision205S7Grouped4Support16Direct

#print axioms solution
