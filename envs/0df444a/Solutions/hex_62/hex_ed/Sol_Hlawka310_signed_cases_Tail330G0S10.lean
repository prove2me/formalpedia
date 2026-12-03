-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T18:51:25.115198+00:00
-- url     : https://prove2.me/submissions/a6845455-de40-42e1-ba63-1afbe214fd36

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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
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























end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle
namespace HlawkaSchatten.DiagonalRealBundle
end HlawkaSchatten.DiagonalRealBundle

set_option autoImplicit false
namespace HlawkaSchatten.DiagonalCutoff12
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators







end HlawkaSchatten.DiagonalCutoff12


set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators
namespace HlawkaSchatten.DiagonalCutoff6




private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]








end HlawkaSchatten.DiagonalCutoff6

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






end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false





private def tail310Escape (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3) (s : Fin 3 → Fin 3 → Bool)
    (i : Fin 3) : Row 16 :=
  asRow ((fun t => ρ*signedPairForm s i (o i 0) t)-signedPairForm s i (o i 1))

private theorem tail310Escape.sound {p : ℝ} {X : Matrix3} (ρ : ℚ) (o : Fin 3 → Fin 3 → Fin 3)
    (s : Fin 3 → Fin 3 → Bool) (i : Fin 3)
    (bound : (ρ:ℝ)*signedPair X s i (o i 0)≤signedPair X s i (o i 1)) :
    (tail310Escape ρ o s i).eval (chartPoint p X)≤(tail310Escape ρ o s i).bound := by
  simpa only [tail310Escape,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_signedPair,
    Rat.cast_zero] using sub_nonpos.mpr bound


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false


private def weakerSmallRow310Rule (r : ℚ) (i : Fin 3) : Row 16 :=
  asRow ((fun j => r*pairNormForm i j)-rowForm i)

private theorem weakerSmallRow310Rule.sound {p : ℝ} {X : Matrix3} (r : ℚ) (i : Fin 3)
    (hr : r≤19/500)
    (cut : (smallRow310Rule i).eval (chartPoint p X)≤(smallRow310Rule i).bound) :
    (weakerSmallRow310Rule r i).eval (chartPoint p X)≤(weakerSmallRow310Rule r i).bound := by
  simp only [smallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat] at cut
  simp only [weakerSmallRow310Rule,asRow_eval,asRow_bound,dot_sub,dot_mul_const,dot_pairNorm,dot_row,
    Rat.cast_zero]
  have cast : (r:ℝ)≤((19/500:ℚ):ℝ) := by exact_mod_cast hr
  have scale : (r:ℝ)≤19/500 := by simpa [Rat.cast_div,Rat.cast_ofNat] using cast
  have H := mul_le_mul_of_nonneg_right scale (lpNorm_nonneg p (pair X i))
  exact sub_nonpos.mpr (H.trans (sub_nonpos.mp cut))


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP50603D16000N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10114455104255, 10114455104258), (10229321200741, 10229321200744), (10344596586746, 10344596586749),
  (10460279579580, 10460279579583), (10576368516193, 10576368516196), (10692861752791, 10692861752794), (10809757664478, 10809757664481),
  (10927054644897, 10927054644900), (11044751105882, 11044751105885), (11162845477126, 11162845477129), (11281336205844, 11281336205847),
  (11400221756461, 11400221756464), (11519500610292, 11519500610295), (11639171265244, 11639171265247), (11759232235513, 11759232235516),
  (11879682051301, 11879682051304), (12000519258527, 12000519258530), (12121742418555, 12121742418558), (12243350107925, 12243350107928),
  (12365340918090, 12365340918093), (12487713455161, 12487713455164), (12610466339655, 12610466339658), (12733598206250, 12733598206253),
  (12857107703553, 12857107703556), (12980993493858, 12980993493861), (13105254252928, 13105254252931), (13229888669762, 13229888669765),
  (13354895446390, 13354895446393), (13480273297652, 13480273297655), (13606020950992, 13606020950995), (13732137146258, 13732137146261),
  (13858620635504, 13858620635507), (13985470182791, 13985470182794), (14112684564003, 14112684564006), (14240262566659, 14240262566662),
  (14368202989732, 14368202989735), (14496504643473, 14496504643476), (14625166349234, 14625166349237), (14754186939299, 14754186939302),
  (14883565256722, 14883565256725), (15013300155158, 15013300155161), (15143390498706, 15143390498709), (15273835161756, 15273835161759),
  (15404633028831, 15404633028834), (15535782994439, 15535782994442), (15667283962929, 15667283962932), (15799134848343, 15799134848346),
  (15931334574278, 15931334574281), (16063882073749, 16063882073752), (16196776289051, 16196776289054), (16330016171627, 16330016171630),
  (16463600681941, 16463600681944), (16597528789346, 16597528789349), (16731799471963, 16731799471966), (16866411716559, 16866411716562),
  (17001364518423, 17001364518426), (17136656881251, 17136656881254), (17272287817031, 17272287817034), (17408256345930, 17408256345933),
  (17544561496178, 17544561496181), (17681202303967, 17681202303970), (17818177813338, 17818177813341), (17955487076076, 17955487076079),
  (18093129151613, 18093129151616), (18231103106918, 18231103106921), (18369408016407, 18369408016410), (18508042961837, 18508042961840),
  (18647007032216, 18647007032219), (18786299323706, 18786299323709), (18925918939535, 18925918939538), (19065864989900, 19065864989903),
  (19206136591883, 19206136591886), (19346732869362, 19346732869365), (19487652952923, 19487652952926), (19628895979779, 19628895979782),
  (19770461093687, 19770461093690), (19912347444864, 19912347444867), (20054554189907, 20054554189910), (20197080491716, 20197080491719),
  (20339925519418, 20339925519421), (20483088448286, 20483088448289), (20626568459670, 20626568459673), (20770364740919, 20770364740922),
  (20914476485311, 20914476485314), (21058902891983, 21058902891986), (21203643165856, 21203643165859), (21348696517575, 21348696517578),
  (21494062163432, 21494062163435), (21639739325306, 21639739325309), (21785727230595, 21785727230598), (21932025112152, 21932025112155),
  (22078632208224, 22078632208227), (22225547762384, 22225547762387), (22372771023476, 22372771023479), (22520301245552, 22520301245555),
  (22668137687812, 22668137687815), (22816279614547, 22816279614550), (22964726295079, 22964726295082), (23113477003711, 23113477003714),
  (23262531019661, 23262531019664), (23411887627017, 23411887627020), (23561546114676, 23561546114679), (23711505776297, 23711505776300),
  (23861765910243, 23861765910246), (24012325819532, 24012325819535), (24163184811786, 24163184811789), (24314342199183, 24314342199186),
  (24465797298404, 24465797298407), (24617549430588, 24617549430591), (24769597921280, 24769597921283), (24921942100390, 24921942100393),
  (25074581302141, 25074581302144), (25227514865026, 25227514865029), (25380742131763, 25380742131766), (25534262449250, 25534262449253),
  (25688075168523, 25688075168526), (25842179644708, 25842179644711), (25996575236985, 25996575236988), (26151261308543, 26151261308546),
  (26306237226538, 26306237226541), (26461502362054, 26461502362057), (26617056090061, 26617056090064), (26772897789379, 26772897789382),
  (26929026842636, 26929026842639), (27085442636229, 27085442636232), (27242144560290, 27242144560293), (27399132008644, 27399132008647),
  (27556404378776, 27556404378779)
]

private def supportGrid310SharedP50603D16000N128 : PowerGrid 128 := ⟨fun i => gridExponents310SharedP50603D16000N128[i.val]!⟩

private theorem supportGridValid310SharedP50603D16000N128 : supportGrid310SharedP50603D16000N128.Valid (50603/34603:ℚ) (50603/34603:ℚ) := by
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

private def supportWords : Array ℕ := #[440413802773011330313343496794979377581124675596041127965328036920209823888648510293769682636428211322892336406917620694197938055951171074046725199247026651775530610769036912587664580463587511339977060736041219473782463790601937737571117163466544284529542971589584232912530848226791578365503545782363270757245696924553846882261729624243635650728488606476727029844162816197178588097676252719275320441481628028855316,
  1040275588340859573881681676098317097582680037310258004015234442581445077497986743403901869787234927391868089038128508591207207396118971488152096733362542267805119426791301394413978954575508314931171726727152809187933124052203081752315808774570484139679685103072799079813369300014907811471331558798905739196311023373060431772245808944469707485916151224401033388872410078237763998956194596653784226667706852659156798,
  975453342804558145945981285282830006690978849966085048167588814515189492161613219826811966052656723195626444390754571977459871872502696830098482867145709224415554725227308292546508438656839951913609333749250167327146341288224246193587022233627295080322849481946955552879078929102343119803142083951327740170050381704097151999022169248679458264489354249210797823521017095617103858530013894384590490374325289087924703,
  1054192725638446892272942524695957718261812768137401993970402950901159352978797113785180485024050456157568438553778141243669751384698331377529764958103007662036945792926269817958949034724690259338425167176309437605411074776493230654326761369894337801736476098893645632843023806799182058043270306812584452199512398796280325159939723958419261441606810611130184983035625788709701518794575299799361052165104592302155057,
  479166814714933341511408244876372793446121351959419934330014368490893307770340027671281373917439947937090960744786230984205309612112492726061239172290063864015909365889299369747832042460050410208297184685851959587515883304165836759357058050379000708910582669064458687921292807124839109738218512426671479778580457623057947278102134005707169692199788774648673094567788706189902893332008798439929429308543334388596928,
  726452299712133971031547416008962369338156412592438944677516536367568345337351595047043044447781026542905974660118579973499600551952846269296885797355845705707628977844232125871529619562689545355317113480523241243252483917036050967507809367299057813430763455914962333459849905367051002573395468270354907147204770257715452570756907292260425225398466237868539446902210219012446486407745136286288978288160464166135683,
  770839015122686780745558208694456489778919688137142829276941773940937202911649770081353397437643105457845624959450103313273743380183152250555577420679052176495589952024229057016543262449032598324731649417527153907263154859302489890919403350902049180586349952036691640825799254859285810383377383657677043857840539177127902616724311682443818944961766730613337877481751174430865307470443328185035619270669328112788919,
  977377059816469137516002726446711192078648880158527582285310828072170877071875459512645650238694158340759033662501919402816296973140859966885097130172424447643784736640787163005806091489787453416100737777889312359456458989545781708118209177668508128402411062911757741817261474803185641687063517714428153841913197682638350723918361666545678123548965455002150994752189000240929405418470945358162890546403715520181369,
  548685325479824611734792389190376118657719881889561490358150347748099036062998599407266893975896314919913510876440586663756770295728110517199076284212947607464920744435062044625006970768797514790354045431783194583293170750005668293172044850561489654937293732080198798648005645446923778991310046668610240115939887623960344217893552210466591849428000777654336321599011722640432536961605802572631212325243478840754403,
  1031952669600662208319293697815985675236647447853869077231180200066156846980743367225444660563711682340601411950571521660993245860514215382979091637698491945727249085299820862865393983558657815101475046255295610806533716462471494425354140253745164603445428167654669541220352460907519607341987671193104586191136922336212815613918042968911736626498469005045008883949715949125712250383117996286276911616036735451905116,
  662036672249038303906328993028667355961370627878105081091939597920682867054560312430523694299260520068268283706110274170912777044911294690213636586331175746796340980540613178407215837410393362120116161719751532114400907115523524062686997397369575622282867072642711091311836074600411469421618938887578228830191312950917992028756242177607514923178022989688789448768452321498532599852795597605764327840947030468428222,
  851354498601446068435611015768492886456887643325761734336626316602957059007297205551570867563974335347191812826180069114282360325882496672094939004046181006256756858166513967558630674739784564862317822987026062115511162043055944389489663881528302021366287738425738277309593097440723547540496111356946347023847936068635043884005197750807496980155941805610162083117262230668849679350381374291737039539585820106137619,
  451830903756142424385913307636669972065119716419206742675480948019571599575045579925977948759903471346928138070591130784163890801094556101996064098226877353110985861391664201526895806808708835864693739467060617436309453968734618455062502257211245405501405977001753331806395081469463976219410442250762984778344380779151474804919224128644220741786281683886074080207192880264571779641673163468052249834727404002834860,
  790925169478554413065073303685343258791062253295312376565339703277976883978061545143768076633758149250884227734389872327799814730323535189678043424436568864698513420543097124185459020948643434188002790187559418059183366804654829558072325219773162948980220022585962020893964959081788554865284388131784723010392314359761208824781932798645347139576114389673655592723876110785696054677604286325566563992777631496110610,
  938894132433729079725386798988020941148032990569099327641230558914328736668051574319034578836462153525667347283956852607998206984695742175852899374969506951192938670776908273068410505934379793071785732264056245953675484221234482131888557156720020231182932172822122172728258116504893176366139495037360342499124131360912662238554075587406870705964597934848738331516378056127695824617771235594957102438656117459992045,
  508943610799852877940345806852088917655026113982253672670724570585235249292569273649372933279964922289421786627751340226344778092015590945971851582196588928973079333772204701211205630276479517485281015944033143445290408714329108778582708049511234966145783118761548453098633802793255838087563093551571048777056237634659899567853907565405035862831137157065323523524427585014847071878779426236150200327889475813976695,
  1165640633095177892105794265052890227224600511379124259128528622413863228327152924279680500866925245132774406233435375046800489767787111268146082749079476658740883952923374235101517399875904614002491977475419788323088388968457144682330354851395936005795147170601240562393306252222968978242934412780317585480466517825327983881360973065962329936651849675146776521138780958672690171641921855089530767290623723710707659,
  590954698851087364969938241096395957024511767825051957862240460786783850385107297363232181884273602726146168896143110329871271322947983071889986611376547363600085210285852480506740648920689888264444065956932391637929831140363435684092918464859675616729613422391791220984472816419480204464618679635440882900119722014166994862781779638458560355077478428129157089572838325879838292275094524416150374520575263378795578,
  847549889037433125701043297150621142931084199375606738384409683098233244766043754881424506877200636304700699035718967266136292113912058945272944194019338777248969275185379968597031935101030310852573648667416452364527392019124940031540795228475061725201729944444559113165023486835680793500272057457498991043143701939409414690799667560078080013217968618387919600805419870799122665366308030895086178761757338410129162,
  896565054747309829176657025474125907011691459346207600969080256795129088256888942178879128352694259248651612661207839651145793501634597878625992883106565892762050187166991278535805987278208608769623728601650409830283260361844972042640916835164419689225020688124079539385811910336505939060469162355518365449507169792438679909822814616413486015676650522288472546871643889952359482072862706847619122736455606003313560,
  863977433819656506262822742380713641180573750374148208561640602769518272003292589129021114391261113525307793065564320587663685002812879406367477302265838645265018958288850437283419067152055461140407903586926018241035450988790424578492975904301129705161565644722787031448733488368352125439289559092155230950677061846671398857698261901087003729785706586720385773962956210056652771949278997890516670551283267495297728,
  654824612580115494771794611617829778776148350158668042039858659461703619622398416997306675118657547346510741863349446793001295670548598871241955462210980347123783873624624018672145917773026750489356857439613072179226318384293502357748865535903415685047011171293980250049321663612070373130424066957015008636568760766032504449518173895984973276422315215777618091843899190309498540343914824358638249738842522388996984,
  660446698513367513769076523830727812376525537516699282374909523129189080956928536472504853199301669381186918237996156480974990449190551565606233572189906943104943950164029916429118717060602183608344102643417727313641474093052856679550913071255981048631530857805560692153292194139119721527904191438885899415144106387193589868316587133663295346641261980265859081597735835748085500955363844113054482085594401371710526,
  819756317849079720704029752877084261573912149191403282983933107160069086493238638902287568316153076315302978897167314063248595109281548418983248419241433171711252282210900575431142975528633294092751677632121015799311523858779125902548196944585190728896762373279457402769124101525476756275617220587787405280762562042449898016796107226228448349284212193514494567169863851461485272440118640031359106507044108185367016,
  774958891439880780298660434634477314002653613492839076237194334977264766479197721196372121123959683932612840788292165352717581870837550331656603542908401992053300459838237193054349040498729777395341635024181523876050459480739452316933099054478952747861905237532204931890790723998178886786103436925865275297547764908490681077623204314082533216608618261644082629760812511886302780828754235671567326191311172563289531,
  545783781986813639920647983308242702522901678053991121710561072538758891009365731030364606572609096983318628175766661516483150795338360199225195477936454816077647451292820108695108278207393545482534568727803870296466994293187746958483327469877929965174250151607504006219929950104939311463608243814791896803615979776047901275078430702631641094153991973783929521441496213240515486010310503942073150012400407945457748,
  1075516705252528067480304118907248219332697465945923767233072067074010203048965123788779883913328255272021885260243965544910302029520696535814724522560826048312809912998426290505429402858417391907629567494195115543588695025040107550716235350662998983906823609158254896916390525835743129201051267060981033341855031826816497383666333838695383002073073553767587843855976581981216753188781155904995864563720352158184095,
  627066274899689854137094230696510168703316790770325010944505634575829690661724519602209048700627214119289616436697948708051971546525143810196126296823025150756743837321146169381275266459078648809269728150523701046139646494865400073075727116655916237696709748784386756240965312998981617730037425795207245793792724996911046453554831233035243039972000895164727489596890066530833085368981091737567836172883833351199206,
  680294553772340086914949415799933207057647232039289922484440162467749065405872683232102271417663467355114595408852158352521442205870815409373403690079176847615023582284371621961529730226764956594133814155568960663628748614757638719571854698867777267575892428725037347157242947247687717061230345966521783583217948651063040117769636242050190328847659684881532815475950921289448442870441249083127426002190289704420411,
  476278683146491875888853406615877575968168901632077120869165897087580752767988512388465326107171230115839841283704401608283691720654906153995294123520334519288056984496220930331034510699269631254413330344128821382495640500256768755341181877504129345340315626048202877947180018737191291276317870619178536217942496278594643064913253521765499460326567740101372731732953166569968852758155753672745043972560323585455155,
  752985326319902924235743972502319732321113627206834640442861499668415841009680292062138052637289205589452998433995123829821391341853353143125495917185860783089418914350613122445047587363004409743100695980376869319553635411143509173164726274729925884423953096058541498176624655345976204825262173853053039643153733669201119699707670711207041593307497424233577499498209435453651080775595943851288091256458647044380690,
  1015207406733573251699403784909850330606372181299245139343762268045172894318577957634617711663691272992839460884876026469981507214965535599280638759721821832735108461884724389007541540603058403412507554015563218949867609386432965892955904105169782977650318959322435799298677890027731069734885229077343741355984998750436375688362748359482451094373737100229736041255165178623056367833420668594320657633216009526099121,
  813019926125369700046644580991613007242618151632696550878207101195872194842317569869284619074936436703895204629106392141697655866687785230420773823460861252839373055270326460006486463376286107340345242902213100073202809955523974757802991317763354462794292180566422483772721184143451369732188047551783962868534407434705372851958478569463780315894032666704362705751076248646108810560727399436982365537511477270039531,
  626368866083249997469199519501214981607432009348947178957600144665059429237634064592284426813204968801450428820924314518073292069852337006232937217093979356466232758575162558304628214168355314984730932621889512225186570332063053033196307641547929451017247401019556898301750312571593723563102193432658985329632175016353014131163066174979419665609879074439789383261428949822754670478754375492560331446164366817118729,
  355597695419975606138543125474436072856876736488555053607289693183434938458504635063209140154308769246803936076899968352435878092312745220187597287947826981610821985213271339187321858756863957223533332581470655471716839751371952105115284388070256942848520399559199279682141398581693041994940612062718160279308546968839475703494501981926314292468868514192587127430748953041098033972949461747128208713635377134756332,
  1107510704202913915019443856146872309937942466987971469637509705569753443158660055416516536248606471876195526639737865463899128558620273938996835996291600922757770336405436544492469076785049687626308247025276296174481664929114598174723902944050350524926190538999900584669919913065326895113525593071475708633564891782631710375121985767520929469837924730212555605532968882378729385016210822408102106774237976234537625,
  625421266149819900489610614499864826239742100481465479790798021843240908474484623626336516175311026594661802928353994321047049069451461879069426227468525041446504764913322843496886751467800870744015238951076749821905916230102738236416085547405867618016471407726823257305683796961090635851300289783612132332997075884685033380640308650180115349482623350413187966495528942859685944921930518257732876189142109773481400,
  1070089572998866651289695161749484520014008471646968785311647294796655903676352834136828960904425858424508138125004894054418823574605600450670863867348414253797539830622726486321598542096447125163647578899233180832813399411488856667207690383704042078889441082993808411957417703390068402291136395164109661686348314816613574902369670577652938239620125108112414946013518653861402038685929451428973427206226011151011927,
  1022390394604015628169433393803826106680632944771894143849123007399665071291144499554343894300682580384550785092473333034744660931028517902191137968001427574854507459999020961277119525030127153922672683084180820911708575651480278540775785219124679109914353303524624830419105445592199102158549780489680884312029767779029383951990708176242065772064791165212304038792549984901929620942942914685660136038426759356903330,
  943459788358558212389348191421401025831002737271144636969576148391765673602962461284062673360503043427279860667138922781921634203837733297073154821572535567903526425610462948789882301211212002685174635795813815238903498785573363176880852637957826878434458326155468100848652722808682906995367148206880081831741875311442011445997616963721532183792309814527657516200964427447378523266878070609532240060538981777917518,
  804800319096464885893174396323290470301519753403385980587488048766537166678042741693053836981098777831264226016201475004182636345256738016925422548714329612112178789502547488899165562159587400646485552852234884391519981871838743372805533378720273237865085778751277624940692720092254672723631399774123087377110440446072582040766284502355361435170514537644883456214928213705299445412028009532730023434404615496598852,
  1064572778757625425526497154060635635642288177542492514180957808601744243088074014585175073704370024626345462096355632892350114503093272369280241990883419891506591865465812752828689911555770375665217862469975734567115057773640070643548665247166129793225337880517979841329426437916077546414278574889358501105396409114251067534362714092606750259312631833133351065622521753700225955259598151338631856459098771717206314,
  860437013088481432207196264794638933229082047290419489331118207776486446035548648544068435805319938255341353885286626277748790815253095756124802835614430364217336469099124193386545181756423158353255187747214047272813037717380290660031432439196618438370663649084705558490720318311798173413669070822457034066188164048958557157033994367428749559373996198104546379947430550488499328632147654656866490162956649821598611,
  814408543576868541066551422375374737858359146552271546871648225804259655492057760622216977820372580354137112512329823403087905717207443625963514397307418489915887313953788856111107612074912175538832153727804575451375579467752759517107687058475823852470237895152386191571748352902370231980252535946288550241936264349641597919621226699813832179253788604220450451755280168892467441265773258597024468165447026499344588,
  432143726249504474392636107084558781353613397656405363002848036388687716746052533587905773344213379074359089472407987301623929508448464078916967775966030134851367272066511297731772923244471658479949345538240300687088433704292654017548737959544553040466403928407953737811054414631371480630125974673670573102305477757410854249971404878782373281505831473883451672506062766637710116268178537060994601828360400073927795,
  1058161920284752434942766347818604928568598293279185691756567823710978072401698629249716889046717783095975330266458455252424572993663681713400089165419192834207494909081950658966472471241109590053619350503870976866703609367327569329575260044778980259472498448821475310233061590760538345940713125003553891454165580063407226701248791170171831503061506323796874679657745050316286996952106776727294525853758155890729842,
  855355547011504653963282850657196494938322981521618399508494080063410181699625208050018549626621901655344222558343593562766962285874468307102979905161394913186961606960236636297243695656476983755762649472295868581524396191727556561060670730934647177948398549044805797185122946702115159737502181819925208464558838041970815193743237576771409423504893952926949163258596728564530418577774788571315761091528490567151050,
  736473373535497312911055223011565395656306581641649622090943818784774491517809431759845048804771745077849269740651645378132617028286096639745701801433886542252379786729581247399474524114866400955301931889218618602605328352563157896901942550076594113558407234862190591463784388344219137434101660932695000421572732651332773823757891657293332433004311256250420613573668041513936006917549951638913924030044151626348265,
  519030974629526506777110556627428340022556255747336355863469425188285431572433677800740540988587271819535318567965673261157491104358357289591016931045639092098114680939095225503708167503341160781213586546286159532595545317190891717721182972502893762278476966500053782010357157097804909781020665366726192626147984486164959345010196333136169672140867679780040734243685926500821580834538038058950706106209554278161944,
  1089264453495068954917734232855001645742431937674003522884846565503666167349147775924376285681604147915111648384941419515120951396948805977453841657401965891099710119230883238673755141282956887324018283643912496890738751875341854217172744732649865080388558102585503151378144551989734294871604897186715010148022831143677261348172159232882420899150368902263873416034656298498696642649030304114628931102149884262230114,
  141369160865017412684183116440907289810140671187171165625649706192449368294944984005182801322704827008704037764454325088564542926599728889366560715603990190]

private def model : ClippedChartReplay 128 806 28 4 where
  core := ⟨⟨(119689103291/104373900000:ℚ),(410050214497/173956500000:ℚ),(877/1250:ℚ),(2455731287791/10000000000000:ℚ),(853657165507/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP50603D16000N128 (by decide) (50603/34603:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006083/10000000000000:ℚ),(31743/2000000:ℚ),(31743/2000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9736863240951/10000000000000:ℚ),(12112621/100000000:ℚ),(1573737/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000006083/10000000000000:ℚ),(3424943/50000000:ℚ),(31743/2000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9736863231083/10000000000000:ℚ),(1358923/20000000:ℚ),(12112621/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3424943/50000000:ℚ),(3424943/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(2113237/5000000:ℚ),(399553/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000006083/10000000000000:ℚ),(31743/2000000:ℚ),(3424943/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9736863231083/10000000000000:ℚ),(12112621/100000000:ℚ),(1358923/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8761118531891/10000000000000:ℚ),(6325503/20000000:ℚ),(399553/6250000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7165534787791/10000000000000:ℚ),(10580393/20000000:ℚ),(2745181/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(399553/6250000:ℚ),(2113237/5000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(2913011/12500000:ℚ),(2113237/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7160243136983/10000000000000:ℚ),(1863909/6250000:ℚ),(40215327/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1163532327409/2000000000000:ℚ),(50608111/100000000:ℚ),(17944303/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6640603986983/10000000000000:ℚ),(40215327/100000000:ℚ),(40215327/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3424943/50000000:ℚ),(24557313/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1261165227409/2000000000000:ℚ),(50608111/100000000:ℚ),(6531329/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1303262228659/2500000000000:ℚ),(9130379/20000000:ℚ),(9130379/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8229257287791/10000000000000:ℚ),(2113237/5000000:ℚ),(1476609/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3997798188003/5000000000000:ℚ),(42021719/100000000:ℚ),(11309087/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8761118531891/10000000000000:ℚ),(6325503/20000000:ℚ),(1476609/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7165534787791/10000000000000:ℚ),(10580393/20000000:ℚ),(252143/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4263050638003/5000000000000:ℚ),(31411621/100000000:ℚ),(11309087/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3487156747691/5000000000000:ℚ),(52631817/100000000:ℚ),(972001/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7160243136983/10000000000000:ℚ),(40215327/100000000:ℚ),(1863909/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1163532327409/2000000000000:ℚ),(17944303/50000000:ℚ),(50608111/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1535976452811/2000000000000:ℚ),(1863909/6250000:ℚ),(1863909/6250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(1261165227409/2000000000000:ℚ),(6531329/25000000:ℚ),(50608111/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2515628159/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2515628159/200000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2515628159/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(1121523106983/10000000000000:ℚ),(1121523106983/10000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩],![⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(806612184167/2000000000000:ℚ),(806612184167/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.split 2 true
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
  (.leaf (decodeClippedLeaf 16 3361160413806448937859359022783617965005887885585239001371950841963543322340415511383982756503812561844634358169324611638816815968288982250095356090379931712350061154662574821050391346825824551090182802352768024088881138341608760709197854392955136 (-224477777651728010988571189/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356044640202136035856139571997544263497481759532862341846791145407425894403223592559040494464553266656291210007209813475004686235338704951539384868434888764694262419871236440058431539909512102481203340636886426233002672427468729994703223022137600 (-224136117647072823749054137/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3361207923409283950406197473750917137464652178906054151759521312945375744537455807037607993512154312547371805344323036932549532122501582972946544055303543427835761827870974955272928094174178555609027092636846003639114393779176529449992828224516352 (-224480949710302953316454137/57985500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3361144525178308095390976109595247111082006038136511072915937637517124436203853094536347965738198390848518115818499833523161018887422281558320973431106208443154177535186295372557181364637884685758290252128126411879560423300743367280409140450730112 (-224476714386003226082990011/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356153802891542717876454404408474343747957071304744957503437717365354490077716457490111433816719702496519901882747817340048169241304669001033797361525283606406840543406396156817815453031725110829799748545363911147947325049236486684538816494022913 (-44828681814305351796017417/11597100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3361175364745060904235520342490302372112058157413587139754637066883252231274744896107277393449971660581049741388119933741633140383021003619297770733289579559737627805224423635938553468995460021351454309259685666858695432394547172777731209556840576 (-44895754481393632480337417/11597100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3345849532650507681460922402384432587714495289332242351836017770646150799160245502216044279810648234207192255092346574922088397751394184454693418742849773955294143135085079865417248919751745754284086221935996526014927855172638832294268549351846146 (-223455230346172937123707063/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3365954507808239151938638562995339937928343714963947654404703847251294508663812868704903555158494779235654102236846945617078066948936346427984869390692727845004881265789094935063484124420716615019959943070271758479674696384759665520494226351042818 (-224797955402391770395881187/57985500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3361498737398123653378509400240464045730432929705586970261801493898713384516752071810492219455611649611871132661309586341397568581171657193621063137006885141826535128406137551338149675302815333306249037565183198834893961032036076804349907883589762 (-224500375071147970811896189/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355223224174185727662662289620256917383658917157785696319882298049534726896172553816567097803928358436039149325543427921424761792289700282887829785449278507555324031811991410001322494138772204404173495434402463176370082974327318044318166346862722 (-112040628651542252335786037/28992750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356827428630852311212727833608192571150464089599099876952505119439477704814603592092452972651510075825742931844982592131495998419824881207537190717502168672407939069230235230816301691839761279577305404709509916129421144237062388506918311657246850 (-224188390703462474241329137/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3351996999159789719362184134345744216469749412960909844274904556664167184083265289480363154529168098177722564757810033460184897423205125614836407097964015267595215450330762247870855546142675914858619667404799789922311396116099318341376393754370178 (-44773157493096632215922417/11597100000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3334597492717405610501957100521933686232159550280561342306694517427011224753244575005769517003378551989049952084848547385002086805699416661345588442760508674436519305774868257921248592685193573861871386450602749542480317491808580910316529496801410 (-111351875306813241346119563/28992750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3351753538492195348108673826666955994178091725082134677330390852012930350230086942879789178520602698957453781052352704040620595271209919525302477715199477018821667785927293914118128842183725471174497693823759448981328206559976505235254128215855234 (-55962382906919174536768531/14496375000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3368583450639195923557931729852184807397809674823665667703950854032970482479052155356247516462190076260661886738053289770727435251740179002712741688464971140922996627944725211301737165287678572347334810351791350823985016070483715793230255870685444 (-224973537510914791604661373/57985500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3363309650302209374511025305369947327318794225393000444602642079374555492535101961139225104047339675316840478707206033418141865978247971959858287421799317435398477811522802861307989986163316928562153199571243653750460340477674751149007194746237188 (-224621313882394228598361373/57985500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3324382224840890207633757694000345617668903752974255774512392093125601002133987178270585924534121525965905485208149380733197418198934772657795059084362604823214102575970249950230378456603689975761446080485875556959394537146666220296043915774832769 (-111010757386289948507992157/28992750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3331308598786112901270587499960506167771003242439727302157568799820888967736065666598631830875788441105450531875242214889941165473579243398296843814203805086922616125005727768734826566603721830166655278200547111018848550802025372428367147018727687 (-111242049212797500274829657/28992750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2681987980460275040224259016526168305292803755601188558493020666044577239633913751868608291039477673731022379402880369877132836051267364779154048831057375074304373217203593198490790275944560826877106112020298957579569352372286072765199294944751879 (-672551937647141769765431753/173956500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290204613598017681551531045420373704298390127610521114148044260743117824621566813952785825366237234195812581093337394717026699981598750973407210504664991425172761177423868365245255352221389634515695720007005235928908107302501872744060174379470978 (-429177609035578633553651/113252929687500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280595978753306654299032031257948865130154674875819549296308054265117072388398065341988928004209774086960039888259218719986561724342969437083822246758182769262541842997312046575759530314044095042537983326304827944143404183737893558067353169236097 (-219097219794621116135546563/57985500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305021723075817942990485844401945598550670252520018541819499036066525063832852503273027106185661495284205956605387937863898122051604811845788341236483956857673362746673689881402014980814456351057913315237853073601098302210028264126624322034339969 (-110364253936489386659052251/28992750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2496152319641904560684827285365760469878386666871936460855265643304463913615373313544964548964643911090242648301732181828328263446264194350178658348000641671068589746059711035843215300135906374201794435718065418288096645408805467707040117855617153 (-335863363053251220583105951/86978250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3345903397704598834389215064197503603491800252370278237118898428119361584064872216758802907076221644870671495343110023894380190184703237542442192222938621928569056036878687638664517968397587050572134582629711496563762971749349383513135346078429444 (-223458824732473825004361373/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257377223183940281135994928414588271081414390537921390348596766043825063875963678041557245663090986774893173606806626319858623633345355587468886623932287260278816826689747680470178527466470210036705398919470953014973681212158492984701112229621889 (-13774477029182181283782457/3624093750000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3299019416115107997615173669352889903135677266080738142843761044538249305381097978886719760914870479566024503725379976577799462706426545358115411390567216546053829248369179419721101817443651060808005134243865853930860544034274570179881833151312132 (-220327640865183695693742061/57985500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350746616218967980347238898230364868801607112295487104595023895826911256628333872810073740916856842045652393143057092118190261684435474503016480353166663130249550426356781824494518756565126206463147672774560461299578707272118067880086630922236164 (-335673427468838730992097389/86978250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3286152466436542979910890047015791731054133866249866901645963545549201577537920329798281744770177757969420085001840613636845315760653044228670705022996197260693402662152279427783506196386907974910418561602721571226789054986862723030321668573950081 (-658404940815630850500789613/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2743169904091331277078505926559065792577529509373236327305903101408699968572033540317567890460409762653964587034628824456139049323253195772269880058673749334821583950661694923800801945080365845372016306007990094500760499309879722707126667903176967 (-134831248165745733671654017/34791300000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3279276441209674928307775824894478178217588448355805332593000399487098555853482931398309959996765163323741083100608171010240293997198210054400059647060269437009214508604053666569112319707555241084384762912306438071736486024432894061296996964667521 (-1095045445776075901811/289927500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2409711384306609345791385841780606846394998415724904968283416554236133308477106855458505013564205806577834102986654199822989192320766074664757994762565420604431078298342298483083960081544676790552552877276663492816964072092513144307243942659797121 (-671293674906488666758470679/173956500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3328889516081272236843820517299306787977786825569516393146269571591694096964882156906590927163562220655170855617159319124111753588924085824324218194223192711560550315648020993827018772623773413919967447708667607304166897579783214859654239792115972 (-222322543654588861847166709/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247540807924324049334161736479301912112499270711432647777949507787456516326743612349778289224801061637720697688729564926366957803371451114454402926652480068013406077381069022123287929083676754884398115213395782310950609170620911521789798709350529 (-43377920366530184129941421/11597100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275925842097946730047181231116766491342509385045799936529260855829501541890710208133631277761392150230318742877687128751365715675610187623809937148809192860455389857229801316913684081849170323759298013944503633627647598078517566798464186763796609 (-6837041242729246866455291/1812046875000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3344244520738968519876864587579377515132659662812450162369518030604892095782886122803849266988851425266192038881517372794100544868086682745518173983106101063542050015812386717068662915920622475429474188630857468984294523201028899519995619165339777 (-37484754270059602465539143/9664250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084891135635645479304747206597553844342604717963011071587486447357814857117044549911329208081391345495959832249710320030500907859612088354914269268876433261819579917060835641260598136169051413276082932646325730321213384223766597224550123150577793 (-670749361810378413046199833/173956500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3363624140951672970154001377811591566762097227423823656633991523928195292803026462606049884382389126180594779812837095675159724720951068223040048824505033724566306762180419267133895623014753243962428448934498157246611294151595363739130385606357253 (-224642317096530794385342061/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278141993160418208286525888199787554421541192059737227932262608805298772748442854256660909534694253256462538589189171061598999633860645756891977431142879777141967136767038355696459029984836059505035194762560709060362731296920203426739482753216773 (-21893332517936750006166481/5798550000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3365924267320908759789512167316475321521359509678488553255600997974243825827180891415884243378541292870884939339169810152728711835559251482517947361701479614572392439726541474173205563357963457028514384761181999546860262675735848973691354348499208 (-224795937557111518087786663/57985500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334616376742654824049632446711477957061668667578542513446859439315429940747428574096471574731370107039927376664063040254545982832059604713205211168270905237817647870604407574788080441914993490511188615517130850373285871659883606738839733261066369 (-22270501613422158265461481/5798550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1310896006020633833625407726125055012965055579538079021742451892141988748701192169692165212310612869417966592123143312143919844603057280828934464841543847000584275664443996448365702434268039473195556297267888205971962975095943818530709354350739721 (-112093350833390125809825091/28992750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2820855085302970459242363573299007082192241960030018707765665288732094569598227890836980596807111085309956823620479058776186428485021342185773187404822882501172096860795566073473503443059645803260426052629215172294722188307206339911566842215248133 (-671884958412044009446495259/173956500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3365160232682784690315139665836166892502413323615957616806797857057860004087616736563686677777159364791539829369042911404588575087504615968307993228396638478058565684244420730170391912289324137036613737378393723946692843802135822882312256030974222 (-112372455196519930994809517/28992750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3258715384283507240702673628314633052858658760173519944205146749312034419211736599044743603844654220535649520614752725099093301761548121521005440954670939119812275443917544392015101027318314001960418438035797931108841920621211653054069475018313857 (-84377576735871730197996863/21744562500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1931995790028259025549643661113957387808341615093386305164100344950342242436567033069401264812292958644265286843009851674024826606597079070079442623032530330540752948123296178049594975300479736320864120391198450321673860129085599818640865580216592 (-672540309062918548192128827/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516369672610982918623263757623406226265941925301484335521738526947440491609445675838947236202133006418620757434549693228250684256668434395982515295243515031067314667008879099815755017260212318109730822685572909618283544794725279862150048875049233 (-37299777941942228279286307/9664250000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324786004371119391738137444987393781284692887457880326587512394876298208747464612172852841726043074200127160544485607218170198037131528690240043734645494404319551641826404969313608460454081832800924573218230382038916609933190508743768515235242254 (-44409696069427517932923857/11597100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3275203169986851724989832418179616524471511406054570520392092788588465280911837819949948252370193946364066959195961108122393876046594761265758606690897158414031838055201051716456293221080700160818412862616140745987153361880243302047985381773082753 (-27342131782765420249248161/7248187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2867169342362420015711577449794759139947464434596600799566766128265026963991374383245510379317073322786507673310516966779332160641073245720342132051278491777526625889565550123030261301546812932931699051470897770970271584933176074344951539085398145 (-84252588925221785888163017/21744562500000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2589626629716524512855135267361283216820495058593205003277280227835146234538828401202333897311461071855259909586152580669793359226029218969946575722024328447920936008610879792257048334293530324146796496683484332302661653238946931519876826903064837 (-669980749751301082082413903/173956500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339614314029411946968676271308367487955286463547342044791418416497666669661107179850880088542135564520223077505159131247899697156630873976950676390900851418194648584805702880635147019266463863747331802034229699189056252466396398407971225207070981 (-669116404204378597138725889/173956500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2858894075981902523190359397730860012382405302868355428612406178340192591152964428625220871171937417034249368286875820562791706868149305319513070582792539400787717794867071536855455045763486839987290308397594673000122095956328380608819515065086082 (-674312304155609935889533951/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2408211211293868535189097985466255200756131643736086336038211571244162804581311994967559471055022130122676554140164136847227001853050693163500580944970244633536228443487162325933203851966257984566098536714171833100685554605621580889259436448256275 (-1788217291845910442632097/463884000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3351056001669881262204385732368585118290750465366520934443830054816890659420367719253540287277184159511686274113224281064490801494299509062242682882202921009889563180932164698203506322233291633896255314419573592371733347013127915155804975799730437 (-2238029469776936420827/579855000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3336834976216676398902155264007244994383374592808589154806494374738822519175959191051104409646917974694513245562503529967737299368858976437398247671742943120152565339520109771461264795444344120960711209010897289122644623237643368923526267364143374 (-668559547816402170539832613/173956500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3030287703134321962895712504357956844100721197045657851921027808450347310111705120721891595846569006741466669503619253810098318963706166271401414305891218698441774551451960822010926032380554860641400319765684271750762762101535497638807003796853004 (-13410369636648054061890263/3479130000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2002532443016949138819337772568127867551476662139676250208105999646214427008765346492695592675028993299249048199772837053412105721707978162460034235513410121284590920991892828667147549360931780293967827163751378786478867298664697612931505525780749 (-67238697521294513561295587/17395650000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3275029306719901286533678229207248901635598563079535537278207363492216593513962505456051308638719446779634609446629579583130909945477395379303451192903355041430155654562553201843857839203363109324602767127682800489005006050937954646982357235048718 (-218725438267702190357672749/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3363140110825867780795798228136552170657637807138871184105502361052067348580958783627628625263773170666099705859929109989551747578048507479529223133616283515299186046515899293979021699116606145072580135705215093670299677784282252109823267285848334 (-336914990170200175943333429/86978250000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3335191310658971240470762169728830383556971213774328502679391349311297079561736319302251632062093418866206082069965416197192139676808991209693237619378007592931851188672328770354687654970964297757179565253279662233942170794519201088420983818084483 (-13364604543723267799150637/3479130000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332479590680093558378852150365696691586296517928424171909750033165501737073692490118892316291179068487426875703553078111533121787371813279863362315488525898341438321051925039458478637980958253395142349543374699692682807642002475103341355193901187 (-222562304875366165683342061/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353040986216368977160882226982087775671383178907399781444100842794587955172343000981286857473395421582722350915894446863276566114009489752162204969381144165968205774431782219098871015637627967136709231447719677737000100994187325743984267314544915 (-3374160176882283347387197/869782500000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2949707066889862097987213422690258776149856864070542968431661370026379115050991626337420199395767640981106481370216967652066350521810048548901407255426438109675309633528953683505162601295036016376855254561032832889115107407930213321759895831163156 (-897674828048377889413/231942000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1830938410774502928986924648346935549009888953860087950531143335147362373294145094245383245398857599421753406720101413694092706075199401119490986144592629967915628072215970316461411645127387825668373002087633394885253361341689190609287690236965141 (-980416566792881340838667/252843750000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2169420654308046301211544190453607753683765563670092741780601348095136939644467541502245106454361589818523774851521853425420865685663603356555282514570237100374614115961523649297898928936043697528298052495931515776948733569695195887064409109934356 (-224829427983005807024780561/57985500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1610547249832820859287783100424159815892866176830968806194488856402928134924701694604860023960305957623994516488886961559950624345038412517457448413967925432763529694458217603915653125190383019370768162164231803302040337995760445807366828303917333 (-223128639411722892418180241/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038539445787636080154966863194503795868454681936921167839384799062162513062241490017166875635342607677464085445583135659832388030865248958593016757530640649725904225129535499462842023962203569912251171650709415963018788156793436973775561582817557 (-222458105581382928655915409/57985500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2857107699287174757355761199104883990063178784233302872513078865538433429227117724956995120787052634523051324073768120251962735207300660974704270829153348031141451554884814556134784242300173710825620787595823648266797033418806031431733312510710038 (-336755065657199361700655543/86978250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1947852093927265105604853338808227318417848542420619710817549006157387829563650745255931585177199211451309166549912564124824861133212628271541902556894359401887790796575955646395424235025931976717112921630657372929436493208329262779068757760569622 (-134813307946114422828686501/34791300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1547901124001257612824878739080252882404747849959972972220360088170565724486954390852348179220070843143309229916496275107508623643670955057814955590349944891949742375703326520452999278878858071386649882955454519183970430251069461556928052273852695 (-134777009728231275938275297/34791300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 970007156262380166116809642690980118802915774277214469692083206439419161717911076316504288095443195597076430626354686201045406873286095868685029644460502972441146508438663624388984348673226917995522766660729411573014729269029031175821518723113239 (-670583757007403440270541281/173956500000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3078854967664143575409819086606235213426816577895802525854587935887091476811089025119920232613864378550796434070224725295584880156283282103342427705461582525723138393593381770201097777704018049059516726138133744933328458854235131056982421781053571 (-15497379569466465795511019/4045500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2893079761773502250489973884208711210157620189508817296160176717415282851048087641800719034760532012226960797325771124147537561524664066796600822240054252969089396862396536414773075558954404978835715710910978736347228168907067050429067356284104979 (-4448024230119743447573/1159710000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2674833956334804919461017994759585293689285836718859967887667833881254265859590100996004349948807921220094639735655798161769359895825950728431248140275858204374043477971035132655722064383527605714783337662198989818897123729728145222651159426388099 (-671126645208384626158526183/173956500000000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2189911384519492312135525177987170977435803196655063476471586140810425389823843157789266521528385275630398577959970887893110619004260589975068699251082634928231270400897862178064117277966962459000478177305861650844619212798444010198723042804216082 (-112124570501730556330351997/28992750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2415619870220493819201448558583932103624011821558001060954178606788111455258919900822801838244983039686283148764997961472272566937947695890045534308083923469448122331538022938240475531391992446728535992202138109391917583630303813362601361822167318 (-221288556347986135452941963/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589746977888873883336896601770962498461360362887847610662196791030672936984712085029989687482365978801212292590251804894946995212047426039772062473738603031187523162829862002265597230366473010823736046555283988187624504471504479495553270347182359 (-167688082496777499890904049/43489125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1673843793587835707097689616815854763994370870135530397828248475672841369964812606088856678683249022467272543710093776868256517779512260928519234448635570909984267519324716066620277329881919125932018523461809766129975311102919678550599199892680979 (-218216321675709726409561889/57985500000000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2988737794481028222881385999544138570760952456601368667929268116384417159359642526615440897306485915741500637565402435057285428453112067798824006914920861926323731336039813359575451566477507681322581974664850899834826502329568328835241598672544005 (-112498090114682498993161019/28992750000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2612619063499143152531540475299030207226904031533273656036760669261701192163510818985090534359236397251762080883032359617863972691379606576890969027993534434903887387304485758185972103365950086791396636754411662536423170590457036871357413334470920 (-337458954552938123157679643/86978250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2120694451402953943709070448114281068779669102069201156160847194065541831992551450789666264821910953321334185358389890564844916433372221530344995951522857270373292175997793661846548335875622713746105963434508532512314626685082569184318152713916680 (-337369357640593548193881917/86978250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2474593482915423029321948218549428565836799797813742315235542938105043762971098548889538134525471266498497088361924523227551825553912729090438343326110880550203598265732989018310597721311851753214884316568853236914524093143073036292578325813420296 (-670018622653532970177926809/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1979882396147299269672269914940413133736307060538953403799106975424238548119681387343785998275537653892239200507087899681972662083385981044833623954528917235096408608193816693970576841616319275007467585629465749218168464702720930099972759852892424 (-335931928908523151177101607/86978250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1794175198794486888646139385745532350657507648915330636162520659511887655595171192609012213586520826812689941465013247705470436949239360266496175755743049267751466897292907513947666138360814258599712709645836123581690102529376471661668727393345801 (-672951144875371228362635417/173956500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2131203893322456774470824976122269831521691389574499359854060221752065882229507595995598054779048665725901291851584649836233976072827402927045299915226187888465304033139806661232511125720459175899234753119184300174939850304228582242070220668125449 (-112070268670867929424691899/28992750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583807548220511794774660489807801699995529111253349619587098063164828281888355213210469589302388737537361913706344119057622598723673417374755142357374003895393716982540946499044820928319829802150940461588772306248266429785877283354161511815401737 (-23167218447624201681403099/5998500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2084332648682410574631435274731069267696769211378028052791712320807977364390316893979945632051759797998134517147645673751169091518570034097285881646562569624177142102634279720561703004143779676235827795058576990331672864867726765346178339847950601 (-33549252651590794340241563/8697825000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2431010038235551944290262081255857894183406131222718078450142893344754390516509049280099721824846924858285039662245375316145500304904163110467911526539499519991964653405863932785237086532715182475720523868558678293519637120205183547978410469146755 (-671901033348773953673281753/173956500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2750037776628677813906615973137489392988146234609395976448854702562771864181016890547246950672269412419868434022870717881322787261945149763099587493392208765668464662599679324449780941541431260838516159105149617147321769561109365442766047962124419 (-674993344094245017966775889/173956500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2280075624507609185677462896606564778968145973063280192699243510055504244981718009376089789829724882546054344152195763942373684664365560659436679806146565743043855267175339509293489532489754333960210011829834590641883951019195808860812557595050113 (-166329210452384220894244817/43489125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1553163333453780833873306680033029922880572038724098508633012121920148383005970044164131806115670511543340009095767121647450304013180147617381656578368825135504140808808614590049951746114830326403835789353935539792351466836888952357741276442198293 (-669847641835279414131904061/173956500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2732784237189738192660583701012411028253437817486991268008131359856036490207974905766765592785383547039402053066002361655204164342795214321243364468755659077321835912928615254414454595259886034391234430545010154697547312871982576209243750968815894 (-672959533488785069331789553/173956500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1995826061454148394599447046763254659221320535675044822160299254697080296534350688527336884502856150387340619483079679346826787014963688142913469670583424990433580852053422165767803152693539604234883741781930542203854999209786593912809960828690711 (-21668559591787716663852521/5611500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1532472172105378166059164228332411807023743061921030189093496768852827443964059868379607011498338726574661328496157228184833369270203184222218430889669645041794971812381380282187253483180370887810771764268307339089376741974111140397223602243567895 (-1676895382954828846661/434891250000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1269677232005953479599877491913190922347050410894543010152222711268173389743018590041316879273070911167541875031555703620507137465276802497155476127820006716974154948890001786589874403747147106371247417588028884754501806554421875671528741046038789 (-83672590831142102093798447/21744562500000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3349061926744342218062704769911290636085457046310269138100128068969859956786603788890050671685539394448653713514696029431994090313518572135729817962098543996091449790007428493130338040788705782072666106945797638324961729973662103968591090470703386 (-27958721369499068910437747/7248187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2064980742404693067919009181611370970626892192521508952001528129972995458868405990568450096557742094628800614463968821988684274286202350801939478745477474500104507915762625080102833926008427154329592437832699319892538995396340993958528383686455425 (-133190638234883587732569179/34791300000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3350161888656452945822704322970348988031653252931195881918713929493390200570319402861335754893167715172579868302305373993892425171185090621308784364499210017583171739301256667455421429251862674694460990457528185844455223824022351287983998342426753 (-27967904145986026411841753/7248187500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2218747030605961295333829939579205590059836654370118046766579076205756345133173058433405568690059698134034912103488762883793893431512304972855849397189066843169711431056694841186690847316356790302791089119808888596448913130746411278718267140993306 (-133840625777649879517149913/34791300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1912283342126400815649496400771876277130358919626338618624615038218451035740075284175030991777086701891208973417987545041365500217794672945546290125471177666598688158460317327596605218114539738525354354463199700077612773192813290259609793838866561 (-663768447246866655972691109/173956500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2068266979548984775202271313308191227112388483295481824442435462951191623974346982081728605911984116055689307198651347750347548887860598057748467119588238024532445820801530565147099980006318575593936756989203660280934440111706024627908930089668880 (-167490184734834564819795709/43489125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387977497503714841382905510899466440857675820649915371828215899304810562349030923182352460228410202071415072384601082955923343716910125525765581695839655446402154210950124707582484164215868551272313245715998878319141816923470905374167969610494225 (-167454586078093459337696123/43489125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3306840580293974131538842050300616908887080266455064230273629956129519746133914013275885252625251456857635872819130399556191435865966868134815929559024250224816592467007940486463743075140444408979922810916931610986933538527984597076067352175767824 (-83350361786020319180280083/21744562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622147485144590355891835235243793089561771388215896976210236291576166709934378413728976351480362136544987645120746392352126007439888978836102596567285880870232939246532100332172451791062678694774756608375443119413158213299099296612260098331160848 (-66967158843903367022369077/17395650000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2391290733966464885532851328099699759627151216728722843949069953102056555853317949259727022002401137574289058009351029303428811672704837153654729164812731714410081405619555629025082312931391730537041151686759791101965210940392821385701950185087249 (-670093333968818684422655551/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1007017579668108955589092443791063326561580394309821291481940275180606256379205376700244964231447826773832112063688276544106677739073731059495518090269591705472908711976054840012324246727362792467671385090368357684225069971515170499604246830395665 (-929194695489005001905781/241606250000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2245753192326272301380146091214544666443822724575146433335334393973616241697956326857130216792630528144215516043655570097501313673933750855187999117687759495261154772251438420639318854675724299561509402984559401741726021997832497566899722110103834 (-670964403226868008910014849/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1457942238020128355961550462659356957558772154018969257241782428839638978080635345728327072165778956894913990690469163337300232209745228495136771288652181262357476590476497470163604849081924028445373520682679389505717323006853564124804774545629466 (-13414219795228013269253387/3479130000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2146900659766769520033750165323523212548887428737683535971604753750208269123252865565738546710100074695616740588233677537392344266073731165935885551415382250876151173372349618816485567116667191131442025564341317744307044871857713865570085096042778 (-669178369493554853627589421/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1478505613123188935045098682635378936060129014276001958285643798768425457806843449283541853773171313456212775532921311032184644699495052793035263476770350144350634021575422559770718787498382568311651157793942566120533540958801697082777470032290074 (-670021982976602239730232011/173956500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1079103816698364561377060677040699629871344294242896780928841001305700811959365473898915686269611363116893341872429306327453034455364520434412085995317188424533501593358383155161600814018473549006675067458684028624807058547760188714895368412323970 (-18574388981870683908751963/4832125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2193543316537039033139552240754420360427801852675300457522682624586144385304565108586830143621556630088571657104313017727101765668194989786939888713785646413726360813981875479599839514095736371741190698848202028097841943762494376517277312958988570 (-23330420679495615281433/6040156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1467937565608083902500507660613724188112760613599993036553067057635264718124831421948738075761793823274377416424300200400595328571902039594113208043801293297462796460667256585216538587752241448338352761697239387457851003436837095664708825079009562 (-74569389660516194506417771/19328500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 973775443965692236138970624355759308606326832972644594472384870846290297961774412805106685657624902651803908803030434539758207784412178386608986935307805575616784152521281347189845345512780245582223931732441950785195568077910994865886844605698177 (-671070248637891305262337549/173956500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1181906314307544610890413128497954159470354911469820971441787519523744431298716303330136416255977671492064935890702949410623248378644453226003318769893974588169883699753198874652605562979579616214397356924941991000328522666909865459100895461802256 (-674502546194125451120247259/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 858959658806944057832875482193251200972112795151154229934743928803226290835425824539656669256130358504333223211239693811244238698960911192081893381082635961743208863361162562499722248873325080706895614801377185652426915373995064576950237899010321 (-670103990286683540938082233/173956500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1148430563677594575611930563071230066091688660576240569639434216159885197427522238876313515909925389646603128664646221611351208121837669496657841485854035673407411289809584485407500095586971883742813417316759669731441482589917765318526307125231888 (-28088711419891986656951843/7248187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1140822281068884600124861045754756417749433469719715496258369808778907850081257220304550565408102103879478783911899900722715171630430350271185888740434097271130970470916753359584042138721510010133196386868294048923636559364931623626346400857170192 (-2617895336627652305365099/679517578125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 711537257024481845363078886580022484857126985957963072443023974426114861704457127755763198145087918631696758719803706965916210006212937737447818114537764794734365340281004049997526783965067064526370180319976500552413231774112160586677893521121553 (-337367439560313906221183827/86978250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2910594760309618881725263983390547645232109267987670384798489430589333357757923139997554610006737517344224267065360579464996230151791188035002654222742935364525762622096993165644735771269626926004614893686865681876642336366054502485013251426943244 (-336002848350641897297310917/86978250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332722009470432774345717344631422350642535281454079204885641443793055585268743627703683495172037808668968923776224352260039196290731230988844432833312158310443723634204854260429614241790911463748004520874361044462023222589625412352580315848159361 (-667735483010555700256183369/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757302604400231763009477172392972651040145965966418618726056362262143383990752187312608135447054024597438630304955185877625830779419814409938714620168487668849064674241831584520050509224327440880704472393214157677280896750397151900070975646417164 (-420137039107001599969/108722812500000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2624924597618777864382536498355697675516660195288544426005509102116735801075768377536851746405660127359568673812761973485361545788906298283971944841818443410833704615866176060887145962922328643756854459980778234798804461243537402773265105027662093 (-129942734230906988072717/33975878906250000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2434347092942962417426930661343371715300909920630056831358081258164464795942249969166040421618748269035088915348958489314746733031491595785609419873714519767526998151961935674547947946116708914290841681128076987642263198524740059894989410139783440 (-13386725415592293484409/3479130000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162564607077545974185143879119231793354722720483171169995568802644744676222042656703970047641957193005401445917587695771121446502159514660214766361561599591409518606850103926325216829522320883619545144182001408299464662890420978047956925928698129 (-74557908214802725642752149/19328500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2237628190692876473655422117760403344520772940290772477969109030484642086909185061587637445169518217661830766754212227997826263330132595283036997450528765213941394972643142844998596481185120101631297302013180446259024806645194814146263418463093018 (-21034172242600908094525631/5436140625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1300327828270872199955971854170663762855685474687849068467401419581939715288299573165401792431475710532865865546795401142681287533059449362325319983207506754695622695066953980621562283575400739131999033597788157411025032884608924907094605162995842 (-219952167720258654324095749/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1487726226831155280010319674499287393646288659427186420820671287563528546688693717951279765111835787212655506848679822067192728891939565926789117727910516774033801976734363460326216757579776574593531759808632660734333282389037371462554270614397197 (-334441862525743153014928733/86978250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2496944354731259771686891735239597756655101558272624705531690417625640755612460610352385174272535981536113476557902798821340894981538333110591120445628648530735972626637224586049409388711846879884988698760922309823419879342155852249644401247908122 (-133814292814834996315096877/34791300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1789334090081559682174961909648768973775539852525265157624569378324915167777774966762487925337622325142573454207719390146842617039028705498448508305809406887000746461367795698979966130346359386084592861794508979818737353715869707046531767579943194 (-770422332839484875546161/199950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503236184683621968099737425015231447281524208741451015501554698686519167950416948415643501938001657472002798940745504634710014781985710025392477362260568036406355239325565073071558659008637433856032921246256627969677748947318822337251916632805505 (-5195291363305862511870751/1348500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1411727219769230761496612846113351919631075485651148846956026342619427023723901749619168813202342904937275166377964783936789208205417992401690153497151061836787484083473651823182068748583356505993235577332599835076737325310359409552808937525485840 (-33700843246506450954299117/8697825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1099026749852691490249829515899117584955679282838298312733816248954152335655599365877659597048983039199495818023083519539127331904596301474089017289883494670933562925159780108098001758337606051662469779123729484825147756194119172365353760957321489 (-336544948519262073583124393/86978250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2836174431711609228743975965669389234312881755713200228278755617197496614427450917798511812700391858554203959936246942474415045932421942824681618086685019112572751719096475241664782922042499260436662892025236412758263699958162500766649608634872090 (-667739650597509495809204137/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757886264038559666573070369293019157923317018423794095061148559429190744160681686722534280432071461372558159573179660522174510772570058217109327738770519574860815027316543441033253693994869370522067875236492029494887974766036916492413969508016257 (-663681720913390231989949529/173956500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2244174383627699645045543605518534396691725199472413096058915379701190056053920968690098719752276541046335671636673165099390764521398828316805227817841597815315860799701370376987945934908630600064841904322316225982988062598178801140169489857360140 (-668343169548691585939801307/173956500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2094589305132885800990667493819186566472244636309649026896581855881400582724959006995646989814182233232492444955211290033340125338960159496229966978746831488643497547466924588110534729804585356638791407629359538551977881536456573891446267229372545 (-3623789677764111807261439/935250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1140017092279182935998890308613170478839829670345592053874238926907560012391570098679251799187017739274144700206638678763328462732609848843911871712784923601222271224004906097305521202690541337190454125919216141128629263394843049482271959907545361 (-134896154641500313284047681/34791300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2101593142652027979679354803647896362533339721276093827219189551987310501242963769997518067630998728782204604571487977053639615595603311139805176830002015177519792515760674253542198192009614191701398304837730259842193837075420977926189366756884609 (-66770585040042898054419847/17395650000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2392543304849522502698751620702187825820082116619860668529590687221829437811833638283244092946246657339107771770092104642084746040861669128154946958575299736352291209972201984019358395826426553549917805553168570343519513144347767562368244697784449 (-672601797832192903302533531/173956500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1911191949654713464557473033796437626429364866964794796140403814610901454803977225192088803789783245379216013236582596799312367781421870227770867499866031652163579514123514199752673478655368506583529280105575482577619893470365111894444030549459216 (-4463089960053297434989/1159710000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1896123877993081717175828304309675082340164745504342833839499087058085425539141003390736013348364836977902164440936906303539662514630447264972057792503136853458967914484847082068701273113906432500505184027448631859400471091233855985206158286717201 (-13390748736146198022889/3479130000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1387600676547462858309357939997620026495225493190121772563734244315451594635564646949982516388379293825019211833925043668314619552511163225872555722220486164864176739389170679594651691580629101573540028923211672806886381811258099482936259273306241 (-21825169660745924191475051/5798550000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2084849550035615587842112087745798951142425378866560026639971137761334353665977786605501383589850906144317617575661820675496536486941197235920055668307873096422874043872602374839484218729570305518820547177978143359785940487910024444564276804276353 (-112281422379233616548891963/28992750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1178841502126900337731278308410799374448744403577577006881087110522882472075827520380235585951140748827082945133491471639162108330548790973359835453693218725939423592767598084836444050949464600299357935900079313280963277977615168312477031392989456 (-673778359366561026033431171/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1113567371153909743282477605225732021882580546310966303036999871936938715605158182577541574684827985989398634298016767905990168286141809040018059994319005255484354598159815067178298182249175892749572117409322446194214737765678187962804324394594577 (-223689772900794570297265661/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1389182793206320768212175423009021079437802069656164915420046156695673470936061505983631283516315732374604915519074384397815809164986430974084625399560726946875804636654997582216196098064499523523885553844442855748251127397420996562242267840061569 (-654758233438445708850930223/173956500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2437305555502788376925136157108390656423056674612405621657131502209031250665770381485697689508445213113211648013360710714986117407903136996956594218009496044236898299625333531823189769902765897905017252246010424927748931739658803878790919649304858 (-74840994215464780319393499/19328500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1943183233571542720765063169423112217871708636321336741538699463200129975655430945119292938864755643024852300572047916423541507938753340573736047830628980101184446999373424483450529349368310255368969100443151694600581937069435648151728362272469121 (-667926977601768175098205841/173956500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2007286398697484388862037297317359652423227902325226271077609416452107221398341584530330566747047777354003848372586402594987811240919005063201494049924945865625058099445902721463983830375448295600588341420209469965827538526951712086917317116461185 (-109912484502358733522367887/28992750000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2167267458678716586654686726499712005488326735459643827322318728287805397924836533429460685201599280386389066659660141958589507877625024785152534822532949397680753083049795098090700827518946326692643752942735617254317407272275998055689310935716112 (-671019544332090510517323233/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1437048118982425083162869707934072382192717180737307498366089449729072967773857148017497909813627128717358383811638002417115697275667928384893041728118692643278068704638760633348854295350961151029435659803005771384716904365355806915923606035595537 (-334565105661996158109133543/86978250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 811584275810068409166004849412301223875493551274749576738517752037782254094301322076659946445410953486212298694690459663665649545625226958570087948516195252793790404638324335496824756763880843090386214225708554419019146547081646316862331470778637 (-134506060189763819170932691/34791300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 339591478871805673859120046073196779159977478659127414189267624145413473315513997412871293613015030371209261170888720374662024821873301745536465077887837605489086168367327061478506609429044242111754232360404991466319989906129301139296850338193537 (-20768361980294656597510799/5436140625000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (101007/32000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤806) (j : Fin n) :
    Fin 806 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough640 : ∀ j : Fin 64,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough704 : ∀ j : Fin 64,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough768 : ∀ j : Fin 64,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem supportThrough806 : ∀ j : Fin 38,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP50603D16000N128 (50603/34603:ℚ) := by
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
  by_cases h448 : j.val<448
  · let offset : Fin 64 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h512 : j.val<512
  · let offset : Fin 64 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough512 offset
    rwa [atIndex] at valid
  by_cases h576 : j.val<576
  · let offset : Fin 64 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough576 offset
    rwa [atIndex] at valid
  by_cases h640 : j.val<640
  · let offset : Fin 64 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough640 offset
    rwa [atIndex] at valid
  by_cases h704 : j.val<704
  · let offset : Fin 64 := ⟨j.val-640,by omega⟩
    have atIndex : supportIndex 640 (by decide) offset=j := by
      apply Fin.ext
      change 640+(j.val-640)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 64 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h806 : j.val<806
  · let offset : Fin 38 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough806 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 806 28 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3361160413806448937859359022783617965005887885585239001371950841963543322340415511383982756503812561844634358169324611638816815968288982250095356090379931712350061154662574821050391346825824551090182802352768024088881138341608760709197854392955136 (-224477777651728010988571189/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356044640202136035856139571997544263497481759532862341846791145407425894403223592559040494464553266656291210007209813475004686235338704951539384868434888764694262419871236440058431539909512102481203340636886426233002672427468729994703223022137600 (-224136117647072823749054137/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3361207923409283950406197473750917137464652178906054151759521312945375744537455807037607993512154312547371805344323036932549532122501582972946544055303543427835761827870974955272928094174178555609027092636846003639114393779176529449992828224516352 (-224480949710302953316454137/57985500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 806 28 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3361144525178308095390976109595247111082006038136511072915937637517124436203853094536347965738198390848518115818499833523161018887422281558320973431106208443154177535186295372557181364637884685758290252128126411879560423300743367280409140450730112 (-224476714386003226082990011/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3356153802891542717876454404408474343747957071304744957503437717365354490077716457490111433816719702496519901882747817340048169241304669001033797361525283606406840543406396156817815453031725110829799748545363911147947325049236486684538816494022913 (-44828681814305351796017417/11597100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3361175364745060904235520342490302372112058157413587139754637066883252231274744896107277393449971660581049741388119933741633140383021003619297770733289579559737627805224423635938553468995460021351454309259685666858695432394547172777731209556840576 (-44895754481393632480337417/11597100000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 3345849532650507681460922402384432587714495289332242351836017770646150799160245502216044279810648234207192255092346574922088397751394184454693418742849773955294143135085079865417248919751745754284086221935996526014927855172638832294268549351846146 (-223455230346172937123707063/57985500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 3365954507808239151938638562995339937928343714963947654404703847251294508663812868704903555158494779235654102236846945617078066948936346427984869390692727845004881265789094935063484124420716615019959943070271758479674696384759665520494226351042818 (-224797955402391770395881187/57985500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 806 28 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3361498737398123653378509400240464045730432929705586970261801493898713384516752071810492219455611649611871132661309586341397568581171657193621063137006885141826535128406137551338149675302815333306249037565183198834893961032036076804349907883589762 (-224500375071147970811896189/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355223224174185727662662289620256917383658917157785696319882298049534726896172553816567097803928358436039149325543427921424761792289700282887829785449278507555324031811991410001322494138772204404173495434402463176370082974327318044318166346862722 (-112040628651542252335786037/28992750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3356827428630852311212727833608192571150464089599099876952505119439477704814603592092452972651510075825742931844982592131495998419824881207537190717502168672407939069230235230816301691839761279577305404709509916129421144237062388506918311657246850 (-224188390703462474241329137/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3351996999159789719362184134345744216469749412960909844274904556664167184083265289480363154529168098177722564757810033460184897423205125614836407097964015267595215450330762247870855546142675914858619667404799789922311396116099318341376393754370178 (-44773157493096632215922417/11597100000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 3334597492717405610501957100521933686232159550280561342306694517427011224753244575005769517003378551989049952084848547385002086805699416661345588442760508674436519305774868257921248592685193573861871386450602749542480317491808580910316529496801410 (-111351875306813241346119563/28992750000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 3351753538492195348108673826666955994178091725082134677330390852012930350230086942879789178520602698957453781052352704040620595271209919525302477715199477018821667785927293914118128842183725471174497693823759448981328206559976505235254128215855234 (-55962382906919174536768531/14496375000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 3368583450639195923557931729852184807397809674823665667703950854032970482479052155356247516462190076260661886738053289770727435251740179002712741688464971140922996627944725211301737165287678572347334810351791350823985016070483715793230255870685444 (-224973537510914791604661373/57985500000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3363309650302209374511025305369947327318794225393000444602642079374555492535101961139225104047339675316840478707206033418141865978247971959858287421799317435398477811522802861307989986163316928562153199571243653750460340477674751149007194746237188 (-224621313882394228598361373/57985500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3324382224840890207633757694000345617668903752974255774512392093125601002133987178270585924534121525965905485208149380733197418198934772657795059084362604823214102575970249950230378456603689975761446080485875556959394537146666220296043915774832769 (-111010757386289948507992157/28992750000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3331308598786112901270587499960506167771003242439727302157568799820888967736065666598631830875788441105450531875242214889941165473579243398296843814203805086922616125005727768734826566603721830166655278200547111018848550802025372428367147018727687 (-111242049212797500274829657/28992750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2681987980460275040224259016526168305292803755601188558493020666044577239633913751868608291039477673731022379402880369877132836051267364779154048831057375074304373217203593198490790275944560826877106112020298957579569352372286072765199294944751879 (-672551937647141769765431753/173956500000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 806 28 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 806 28 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290204613598017681551531045420373704298390127610521114148044260743117824621566813952785825366237234195812581093337394717026699981598750973407210504664991425172761177423868365245255352221389634515695720007005235928908107302501872744060174379470978 (-429177609035578633553651/113252929687500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3280595978753306654299032031257948865130154674875819549296308054265117072388398065341988928004209774086960039888259218719986561724342969437083822246758182769262541842997312046575759530314044095042537983326304827944143404183737893558067353169236097 (-219097219794621116135546563/57985500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3305021723075817942990485844401945598550670252520018541819499036066525063832852503273027106185661495284205956605387937863898122051604811845788341236483956857673362746673689881402014980814456351057913315237853073601098302210028264126624322034339969 (-110364253936489386659052251/28992750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2496152319641904560684827285365760469878386666871936460855265643304463913615373313544964548964643911090242648301732181828328263446264194350178658348000641671068589746059711035843215300135906374201794435718065418288096645408805467707040117855617153 (-335863363053251220583105951/86978250000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3345903397704598834389215064197503603491800252370278237118898428119361584064872216758802907076221644870671495343110023894380190184703237542442192222938621928569056036878687638664517968397587050572134582629711496563762971749349383513135346078429444 (-223458824732473825004361373/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3257377223183940281135994928414588271081414390537921390348596766043825063875963678041557245663090986774893173606806626319858623633345355587468886623932287260278816826689747680470178527466470210036705398919470953014973681212158492984701112229621889 (-13774477029182181283782457/3624093750000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3299019416115107997615173669352889903135677266080738142843761044538249305381097978886719760914870479566024503725379976577799462706426545358115411390567216546053829248369179419721101817443651060808005134243865853930860544034274570179881833151312132 (-220327640865183695693742061/57985500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350746616218967980347238898230364868801607112295487104595023895826911256628333872810073740916856842045652393143057092118190261684435474503016480353166663130249550426356781824494518756565126206463147672774560461299578707272118067880086630922236164 (-335673427468838730992097389/86978250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3286152466436542979910890047015791731054133866249866901645963545549201577537920329798281744770177757969420085001840613636845315760653044228670705022996197260693402662152279427783506196386907974910418561602721571226789054986862723030321668573950081 (-658404940815630850500789613/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2743169904091331277078505926559065792577529509373236327305903101408699968572033540317567890460409762653964587034628824456139049323253195772269880058673749334821583950661694923800801945080365845372016306007990094500760499309879722707126667903176967 (-134831248165745733671654017/34791300000000000000000000:ℚ) true))))

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3279276441209674928307775824894478178217588448355805332593000399487098555853482931398309959996765163323741083100608171010240293997198210054400059647060269437009214508604053666569112319707555241084384762912306438071736486024432894061296996964667521 (-1095045445776075901811/289927500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2409711384306609345791385841780606846394998415724904968283416554236133308477106855458505013564205806577834102986654199822989192320766074664757994762565420604431078298342298483083960081544676790552552877276663492816964072092513144307243942659797121 (-671293674906488666758470679/173956500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 806 28 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree18 packedTree23

private theorem packedTree24OK : packedTree24.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 806 28 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3328889516081272236843820517299306787977786825569516393146269571591694096964882156906590927163562220655170855617159319124111753588924085824324218194223192711560550315648020993827018772623773413919967447708667607304166897579783214859654239792115972 (-222322543654588861847166709/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3247540807924324049334161736479301912112499270711432647777949507787456516326743612349778289224801061637720697688729564926366957803371451114454402926652480068013406077381069022123287929083676754884398115213395782310950609170620911521789798709350529 (-43377920366530184129941421/11597100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3275925842097946730047181231116766491342509385045799936529260855829501541890710208133631277761392150230318742877687128751365715675610187623809937148809192860455389857229801316913684081849170323759298013944503633627647598078517566798464186763796609 (-6837041242729246866455291/1812046875000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3344244520738968519876864587579377515132659662812450162369518030604892095782886122803849266988851425266192038881517372794100544868086682745518173983106101063542050015812386717068662915920622475429474188630857468984294523201028899519995619165339777 (-37484754270059602465539143/9664250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3084891135635645479304747206597553844342604717963011071587486447357814857117044549911329208081391345495959832249710320030500907859612088354914269268876433261819579917060835641260598136169051413276082932646325730321213384223766597224550123150577793 (-670749361810378413046199833/173956500000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 806 28 4 :=
  .split 2 false packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3363624140951672970154001377811591566762097227423823656633991523928195292803026462606049884382389126180594779812837095675159724720951068223040048824505033724566306762180419267133895623014753243962428448934498157246611294151595363739130385606357253 (-224642317096530794385342061/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3278141993160418208286525888199787554421541192059737227932262608805298772748442854256660909534694253256462538589189171061598999633860645756891977431142879777141967136767038355696459029984836059505035194762560709060362731296920203426739482753216773 (-21893332517936750006166481/5798550000000000000000000:ℚ) true))

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3365924267320908759789512167316475321521359509678488553255600997974243825827180891415884243378541292870884939339169810152728711835559251482517947361701479614572392439726541474173205563357963457028514384761181999546860262675735848973691354348499208 (-224795937557111518087786663/57985500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3334616376742654824049632446711477957061668667578542513446859439315429940747428574096471574731370107039927376664063040254545982832059604713205211168270905237817647870604407574788080441914993490511188615517130850373285871659883606738839733261066369 (-22270501613422158265461481/5798550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1310896006020633833625407726125055012965055579538079021742451892141988748701192169692165212310612869417966592123143312143919844603057280828934464841543847000584275664443996448365702434268039473195556297267888205971962975095943818530709354350739721 (-112093350833390125809825091/28992750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2820855085302970459242363573299007082192241960030018707765665288732094569598227890836980596807111085309956823620479058776186428485021342185773187404822882501172096860795566073473503443059645803260426052629215172294722188307206339911566842215248133 (-671884958412044009446495259/173956500000000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3365160232682784690315139665836166892502413323615957616806797857057860004087616736563686677777159364791539829369042911404588575087504615968307993228396638478058565684244420730170391912289324137036613737378393723946692843802135822882312256030974222 (-112372455196519930994809517/28992750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3258715384283507240702673628314633052858658760173519944205146749312034419211736599044743603844654220535649520614752725099093301761548121521005440954670939119812275443917544392015101027318314001960418438035797931108841920621211653054069475018313857 (-84377576735871730197996863/21744562500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1931995790028259025549643661113957387808341615093386305164100344950342242436567033069401264812292958644265286843009851674024826606597079070079442623032530330540752948123296178049594975300479736320864120391198450321673860129085599818640865580216592 (-672540309062918548192128827/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516369672610982918623263757623406226265941925301484335521738526947440491609445675838947236202133006418620757434549693228250684256668434395982515295243515031067314667008879099815755017260212318109730822685572909618283544794725279862150048875049233 (-37299777941942228279286307/9664250000000000000000000:ℚ) true))))

private theorem packedTree32OK : packedTree32.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3324786004371119391738137444987393781284692887457880326587512394876298208747464612172852841726043074200127160544485607218170198037131528690240043734645494404319551641826404969313608460454081832800924573218230382038916609933190508743768515235242254 (-44409696069427517932923857/11597100000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3275203169986851724989832418179616524471511406054570520392092788588465280911837819949948252370193946364066959195961108122393876046594761265758606690897158414031838055201051716456293221080700160818412862616140745987153361880243302047985381773082753 (-27342131782765420249248161/7248187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2867169342362420015711577449794759139947464434596600799566766128265026963991374383245510379317073322786507673310516966779332160641073245720342132051278491777526625889565550123030261301546812932931699051470897770970271584933176074344951539085398145 (-84252588925221785888163017/21744562500000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 2589626629716524512855135267361283216820495058593205003277280227835146234538828401202333897311461071855259909586152580669793359226029218969946575722024328447920936008610879792257048334293530324146796496683484332302661653238946931519876826903064837 (-669980749751301082082413903/173956500000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3339614314029411946968676271308367487955286463547342044791418416497666669661107179850880088542135564520223077505159131247899697156630873976950676390900851418194648584805702880635147019266463863747331802034229699189056252466396398407971225207070981 (-669116404204378597138725889/173956500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2858894075981902523190359397730860012382405302868355428612406178340192591152964428625220871171937417034249368286875820562791706868149305319513070582792539400787717794867071536855455045763486839987290308397594673000122095956328380608819515065086082 (-674312304155609935889533951/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2408211211293868535189097985466255200756131643736086336038211571244162804581311994967559471055022130122676554140164136847227001853050693163500580944970244633536228443487162325933203851966257984566098536714171833100685554605621580889259436448256275 (-1788217291845910442632097/463884000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3351056001669881262204385732368585118290750465366520934443830054816890659420367719253540287277184159511686274113224281064490801494299509062242682882202921009889563180932164698203506322233291633896255314419573592371733347013127915155804975799730437 (-2238029469776936420827/579855000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3336834976216676398902155264007244994383374592808589154806494374738822519175959191051104409646917974694513245562503529967737299368858976437398247671742943120152565339520109771461264795444344120960711209010897289122644623237643368923526267364143374 (-668559547816402170539832613/173956500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3030287703134321962895712504357956844100721197045657851921027808450347310111705120721891595846569006741466669503619253810098318963706166271401414305891218698441774551451960822010926032380554860641400319765684271750762762101535497638807003796853004 (-13410369636648054061890263/3479130000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2002532443016949138819337772568127867551476662139676250208105999646214427008765346492695592675028993299249048199772837053412105721707978162460034235513410121284590920991892828667147549360931780293967827163751378786478867298664697612931505525780749 (-67238697521294513561295587/17395650000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3275029306719901286533678229207248901635598563079535537278207363492216593513962505456051308638719446779634609446629579583130909945477395379303451192903355041430155654562553201843857839203363109324602767127682800489005006050937954646982357235048718 (-218725438267702190357672749/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3363140110825867780795798228136552170657637807138871184105502361052067348580958783627628625263773170666099705859929109989551747578048507479529223133616283515299186046515899293979021699116606145072580135705215093670299677784282252109823267285848334 (-336914990170200175943333429/86978250000000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree38 packedTree41

private theorem packedTree42OK : packedTree42.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree35 packedTree42

private theorem packedTree43OK : packedTree43.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3335191310658971240470762169728830383556971213774328502679391349311297079561736319302251632062093418866206082069965416197192139676808991209693237619378007592931851188672328770354687654970964297757179565253279662233942170794519201088420983818084483 (-13364604543723267799150637/3479130000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332479590680093558378852150365696691586296517928424171909750033165501737073692490118892316291179068487426875703553078111533121787371813279863362315488525898341438321051925039458478637980958253395142349543374699692682807642002475103341355193901187 (-222562304875366165683342061/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3353040986216368977160882226982087775671383178907399781444100842794587955172343000981286857473395421582722350915894446863276566114009489752162204969381144165968205774431782219098871015637627967136709231447719677737000100994187325743984267314544915 (-3374160176882283347387197/869782500000000000000000:ℚ) true)))

private theorem packedTree44OK : packedTree44.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree45 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2949707066889862097987213422690258776149856864070542968431661370026379115050991626337420199395767640981106481370216967652066350521810048548901407255426438109675309633528953683505162601295036016376855254561032832889115107407930213321759895831163156 (-897674828048377889413/231942000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1830938410774502928986924648346935549009888953860087950531143335147362373294145094245383245398857599421753406720101413694092706075199401119490986144592629967915628072215970316461411645127387825668373002087633394885253361341689190609287690236965141 (-980416566792881340838667/252843750000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2169420654308046301211544190453607753683765563670092741780601348095136939644467541502245106454361589818523774851521853425420865685663603356555282514570237100374614115961523649297898928936043697528298052495931515776948733569695195887064409109934356 (-224829427983005807024780561/57985500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1610547249832820859287783100424159815892866176830968806194488856402928134924701694604860023960305957623994516488886961559950624345038412517457448413967925432763529694458217603915653125190383019370768162164231803302040337995760445807366828303917333 (-223128639411722892418180241/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1038539445787636080154966863194503795868454681936921167839384799062162513062241490017166875635342607677464085445583135659832388030865248958593016757530640649725904225129535499462842023962203569912251171650709415963018788156793436973775561582817557 (-222458105581382928655915409/57985500000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2857107699287174757355761199104883990063178784233302872513078865538433429227117724956995120787052634523051324073768120251962735207300660974704270829153348031141451554884814556134784242300173710825620787595823648266797033418806031431733312510710038 (-336755065657199361700655543/86978250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1947852093927265105604853338808227318417848542420619710817549006157387829563650745255931585177199211451309166549912564124824861133212628271541902556894359401887790796575955646395424235025931976717112921630657372929436493208329262779068757760569622 (-134813307946114422828686501/34791300000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1547901124001257612824878739080252882404747849959972972220360088170565724486954390852348179220070843143309229916496275107508623643670955057814955590349944891949742375703326520452999278878858071386649882955454519183970430251069461556928052273852695 (-134777009728231275938275297/34791300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 970007156262380166116809642690980118802915774277214469692083206439419161717911076316504288095443195597076430626354686201045406873286095868685029644460502972441146508438663624388984348673226917995522766660729411573014729269029031175821518723113239 (-670583757007403440270541281/173956500000000000000000000:ℚ) true)))

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree44 packedTree49

private theorem packedTree50OK : packedTree50.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3078854967664143575409819086606235213426816577895802525854587935887091476811089025119920232613864378550796434070224725295584880156283282103342427705461582525723138393593381770201097777704018049059516726138133744933328458854235131056982421781053571 (-15497379569466465795511019/4045500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2893079761773502250489973884208711210157620189508817296160176717415282851048087641800719034760532012226960797325771124147537561524664066796600822240054252969089396862396536414773075558954404978835715710910978736347228168907067050429067356284104979 (-4448024230119743447573/1159710000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2674833956334804919461017994759585293689285836718859967887667833881254265859590100996004349948807921220094639735655798161769359895825950728431248140275858204374043477971035132655722064383527605714783337662198989818897123729728145222651159426388099 (-671126645208384626158526183/173956500000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2189911384519492312135525177987170977435803196655063476471586140810425389823843157789266521528385275630398577959970887893110619004260589975068699251082634928231270400897862178064117277966962459000478177305861650844619212798444010198723042804216082 (-112124570501730556330351997/28992750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2415619870220493819201448558583932103624011821558001060954178606788111455258919900822801838244983039686283148764997961472272566937947695890045534308083923469448122331538022938240475531391992446728535992202138109391917583630303813362601361822167318 (-221288556347986135452941963/57985500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1589746977888873883336896601770962498461360362887847610662196791030672936984712085029989687482365978801212292590251804894946995212047426039772062473738603031187523162829862002265597230366473010823736046555283988187624504471504479495553270347182359 (-167688082496777499890904049/43489125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1673843793587835707097689616815854763994370870135530397828248475672841369964812606088856678683249022467272543710093776868256517779512260928519234448635570909984267519324716066620277329881919125932018523461809766129975311102919678550599199892680979 (-218216321675709726409561889/57985500000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree50 packedTree53

private theorem packedTree54OK : packedTree54.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 2988737794481028222881385999544138570760952456601368667929268116384417159359642526615440897306485915741500637565402435057285428453112067798824006914920861926323731336039813359575451566477507681322581974664850899834826502329568328835241598672544005 (-112498090114682498993161019/28992750000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2612619063499143152531540475299030207226904031533273656036760669261701192163510818985090534359236397251762080883032359617863972691379606576890969027993534434903887387304485758185972103365950086791396636754411662536423170590457036871357413334470920 (-337458954552938123157679643/86978250000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2120694451402953943709070448114281068779669102069201156160847194065541831992551450789666264821910953321334185358389890564844916433372221530344995951522857270373292175997793661846548335875622713746105963434508532512314626685082569184318152713916680 (-337369357640593548193881917/86978250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2474593482915423029321948218549428565836799797813742315235542938105043762971098548889538134525471266498497088361924523227551825553912729090438343326110880550203598265732989018310597721311851753214884316568853236914524093143073036292578325813420296 (-670018622653532970177926809/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1979882396147299269672269914940413133736307060538953403799106975424238548119681387343785998275537653892239200507087899681972662083385981044833623954528917235096408608193816693970576841616319275007467585629465749218168464702720930099972759852892424 (-335931928908523151177101607/86978250000000000000000000:ℚ) true))))

private theorem packedTree56OK : packedTree56.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 806 28 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1794175198794486888646139385745532350657507648915330636162520659511887655595171192609012213586520826812689941465013247705470436949239360266496175755743049267751466897292907513947666138360814258599712709645836123581690102529376471661668727393345801 (-672951144875371228362635417/173956500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2131203893322456774470824976122269831521691389574499359854060221752065882229507595995598054779048665725901291851584649836233976072827402927045299915226187888465304033139806661232511125720459175899234753119184300174939850304228582242070220668125449 (-112070268670867929424691899/28992750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583807548220511794774660489807801699995529111253349619587098063164828281888355213210469589302388737537361913706344119057622598723673417374755142357374003895393716982540946499044820928319829802150940461588772306248266429785877283354161511815401737 (-23167218447624201681403099/5998500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2084332648682410574631435274731069267696769211378028052791712320807977364390316893979945632051759797998134517147645673751169091518570034097285881646562569624177142102634279720561703004143779676235827795058576990331672864867726765346178339847950601 (-33549252651590794340241563/8697825000000000000000000:ℚ) true))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree56 packedTree57

private theorem packedTree58OK : packedTree58.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree55 packedTree58

private theorem packedTree59OK : packedTree59.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 2431010038235551944290262081255857894183406131222718078450142893344754390516509049280099721824846924858285039662245375316145500304904163110467911526539499519991964653405863932785237086532715182475720523868558678293519637120205183547978410469146755 (-671901033348773953673281753/173956500000000000000000000:ℚ) true)

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 806 28 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2750037776628677813906615973137489392988146234609395976448854702562771864181016890547246950672269412419868434022870717881322787261945149763099587493392208765668464662599679324449780941541431260838516159105149617147321769561109365442766047962124419 (-674993344094245017966775889/173956500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2280075624507609185677462896606564778968145973063280192699243510055504244981718009376089789829724882546054344152195763942373684664365560659436679806146565743043855267175339509293489532489754333960210011829834590641883951019195808860812557595050113 (-166329210452384220894244817/43489125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1553163333453780833873306680033029922880572038724098508633012121920148383005970044164131806115670511543340009095767121647450304013180147617381656578368825135504140808808614590049951746114830326403835789353935539792351466836888952357741276442198293 (-669847641835279414131904061/173956500000000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2732784237189738192660583701012411028253437817486991268008131359856036490207974905766765592785383547039402053066002361655204164342795214321243364468755659077321835912928615254414454595259886034391234430545010154697547312871982576209243750968815894 (-672959533488785069331789553/173956500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1995826061454148394599447046763254659221320535675044822160299254697080296534350688527336884502856150387340619483079679346826787014963688142913469670583424990433580852053422165767803152693539604234883741781930542203854999209786593912809960828690711 (-21668559591787716663852521/5611500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1532472172105378166059164228332411807023743061921030189093496768852827443964059868379607011498338726574661328496157228184833369270203184222218430889669645041794971812381380282187253483180370887810771764268307339089376741974111140397223602243567895 (-1676895382954828846661/434891250000000000000:ℚ) true)))

private theorem packedTree62OK : packedTree62.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 1269677232005953479599877491913190922347050410894543010152222711268173389743018590041316879273070911167541875031555703620507137465276802497155476127820006716974154948890001786589874403747147106371247417588028884754501806554421875671528741046038789 (-83672590831142102093798447/21744562500000000000000000:ℚ) true)

private theorem packedTree64OK : packedTree64.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree60 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree59 packedTree66

private theorem packedTree67OK : packedTree67.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree54 packedTree67

private theorem packedTree68OK : packedTree68.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3349061926744342218062704769911290636085457046310269138100128068969859956786603788890050671685539394448653713514696029431994090313518572135729817962098543996091449790007428493130338040788705782072666106945797638324961729973662103968591090470703386 (-27958721369499068910437747/7248187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2064980742404693067919009181611370970626892192521508952001528129972995458868405990568450096557742094628800614463968821988684274286202350801939478745477474500104507915762625080102833926008427154329592437832699319892538995396340993958528383686455425 (-133190638234883587732569179/34791300000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 806 28 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3350161888656452945822704322970348988031653252931195881918713929493390200570319402861335754893167715172579868302305373993892425171185090621308784364499210017583171739301256667455421429251862674694460990457528185844455223824022351287983998342426753 (-27967904145986026411841753/7248187500000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2218747030605961295333829939579205590059836654370118046766579076205756345133173058433405568690059698134034912103488762883793893431512304972855849397189066843169711431056694841186690847316356790302791089119808888596448913130746411278718267140993306 (-133840625777649879517149913/34791300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1912283342126400815649496400771876277130358919626338618624615038218451035740075284175030991777086701891208973417987545041365500217794672945546290125471177666598688158460317327596605218114539738525354354463199700077612773192813290259609793838866561 (-663768447246866655972691109/173956500000000000000000000:ℚ) true)))

private theorem packedTree70OK : packedTree70.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2068266979548984775202271313308191227112388483295481824442435462951191623974346982081728605911984116055689307198651347750347548887860598057748467119588238024532445820801530565147099980006318575593936756989203660280934440111706024627908930089668880 (-167490184734834564819795709/43489125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1387977497503714841382905510899466440857675820649915371828215899304810562349030923182352460228410202071415072384601082955923343716910125525765581695839655446402154210950124707582484164215868551272313245715998878319141816923470905374167969610494225 (-167454586078093459337696123/43489125000000000000000000:ℚ) true))

private theorem packedTree72OK : packedTree72.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3306840580293974131538842050300616908887080266455064230273629956129519746133914013275885252625251456857635872819130399556191435865966868134815929559024250224816592467007940486463743075140444408979922810916931610986933538527984597076067352175767824 (-83350361786020319180280083/21744562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622147485144590355891835235243793089561771388215896976210236291576166709934378413728976351480362136544987645120746392352126007439888978836102596567285880870232939246532100332172451791062678694774756608375443119413158213299099296612260098331160848 (-66967158843903367022369077/17395650000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2391290733966464885532851328099699759627151216728722843949069953102056555853317949259727022002401137574289058009351029303428811672704837153654729164812731714410081405619555629025082312931391730537041151686759791101965210940392821385701950185087249 (-670093333968818684422655551/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1007017579668108955589092443791063326561580394309821291481940275180606256379205376700244964231447826773832112063688276544106677739073731059495518090269591705472908711976054840012324246727362792467671385090368357684225069971515170499604246830395665 (-929194695489005001905781/241606250000000000000000:ℚ) true)))

private theorem packedTree73OK : packedTree73.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree71 packedTree74

private theorem packedTree75OK : packedTree75.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 806 28 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2245753192326272301380146091214544666443822724575146433335334393973616241697956326857130216792630528144215516043655570097501313673933750855187999117687759495261154772251438420639318854675724299561509402984559401741726021997832497566899722110103834 (-670964403226868008910014849/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1457942238020128355961550462659356957558772154018969257241782428839638978080635345728327072165778956894913990690469163337300232209745228495136771288652181262357476590476497470163604849081924028445373520682679389505717323006853564124804774545629466 (-13414219795228013269253387/3479130000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2146900659766769520033750165323523212548887428737683535971604753750208269123252865565738546710100074695616740588233677537392344266073731165935885551415382250876151173372349618816485567116667191131442025564341317744307044871857713865570085096042778 (-669178369493554853627589421/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1478505613123188935045098682635378936060129014276001958285643798768425457806843449283541853773171313456212775532921311032184644699495052793035263476770350144350634021575422559770718787498382568311651157793942566120533540958801697082777470032290074 (-670021982976602239730232011/173956500000000000000000000:ℚ) true)))

private theorem packedTree76OK : packedTree76.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 806 28 4 :=
  .leaf (decodeClippedLeaf 16 1079103816698364561377060677040699629871344294242896780928841001305700811959365473898915686269611363116893341872429306327453034455364520434412085995317188424533501593358383155161600814018473549006675067458684028624807058547760188714895368412323970 (-18574388981870683908751963/4832125000000000000000000:ℚ) true)

private theorem packedTree77OK : packedTree77.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree78 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree76 packedTree77

private theorem packedTree78OK : packedTree78.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree76OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2193543316537039033139552240754420360427801852675300457522682624586144385304565108586830143621556630088571657104313017727101765668194989786939888713785646413726360813981875479599839514095736371741190698848202028097841943762494376517277312958988570 (-23330420679495615281433/6040156250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1467937565608083902500507660613724188112760613599993036553067057635264718124831421948738075761793823274377416424300200400595328571902039594113208043801293297462796460667256585216538587752241448338352761697239387457851003436837095664708825079009562 (-74569389660516194506417771/19328500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 973775443965692236138970624355759308606326832972644594472384870846290297961774412805106685657624902651803908803030434539758207784412178386608986935307805575616784152521281347189845345512780245582223931732441950785195568077910994865886844605698177 (-671070248637891305262337549/173956500000000000000000000:ℚ) true))

private theorem packedTree79OK : packedTree79.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree80 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree78 packedTree79

private theorem packedTree80OK : packedTree80.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree78OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1181906314307544610890413128497954159470354911469820971441787519523744431298716303330136416255977671492064935890702949410623248378644453226003318769893974588169883699753198874652605562979579616214397356924941991000328522666909865459100895461802256 (-674502546194125451120247259/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 858959658806944057832875482193251200972112795151154229934743928803226290835425824539656669256130358504333223211239693811244238698960911192081893381082635961743208863361162562499722248873325080706895614801377185652426915373995064576950237899010321 (-670103990286683540938082233/173956500000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1148430563677594575611930563071230066091688660576240569639434216159885197427522238876313515909925389646603128664646221611351208121837669496657841485854035673407411289809584485407500095586971883742813417316759669731441482589917765318526307125231888 (-28088711419891986656951843/7248187500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1140822281068884600124861045754756417749433469719715496258369808778907850081257220304550565408102103879478783911899900722715171630430350271185888740434097271130970470916753359584042138721510010133196386868294048923636559364931623626346400857170192 (-2617895336627652305365099/679517578125000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 711537257024481845363078886580022484857126985957963072443023974426114861704457127755763198145087918631696758719803706965916210006212937737447818114537764794734365340281004049997526783965067064526370180319976500552413231774112160586677893521121553 (-337367439560313906221183827/86978250000000000000000000:ℚ) true))

private theorem packedTree82OK : packedTree82.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree80 packedTree83

private theorem packedTree84OK : packedTree84.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree83OK⟩

private def packedTree85 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree75 packedTree84

private theorem packedTree85OK : packedTree85.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree84OK⟩

private def packedTree86 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2910594760309618881725263983390547645232109267987670384798489430589333357757923139997554610006737517344224267065360579464996230151791188035002654222742935364525762622096993165644735771269626926004614893686865681876642336366054502485013251426943244 (-336002848350641897297310917/86978250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3332722009470432774345717344631422350642535281454079204885641443793055585268743627703683495172037808668968923776224352260039196290731230988844432833312158310443723634204854260429614241790911463748004520874361044462023222589625412352580315848159361 (-667735483010555700256183369/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757302604400231763009477172392972651040145965966418618726056362262143383990752187312608135447054024597438630304955185877625830779419814409938714620168487668849064674241831584520050509224327440880704472393214157677280896750397151900070975646417164 (-420137039107001599969/108722812500000000000:ℚ) true)))

private theorem packedTree86OK : packedTree86.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree87 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2624924597618777864382536498355697675516660195288544426005509102116735801075768377536851746405660127359568673812761973485361545788906298283971944841818443410833704615866176060887145962922328643756854459980778234798804461243537402773265105027662093 (-129942734230906988072717/33975878906250000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2434347092942962417426930661343371715300909920630056831358081258164464795942249969166040421618748269035088915348958489314746733031491595785609419873714519767526998151961935674547947946116708914290841681128076987642263198524740059894989410139783440 (-13386725415592293484409/3479130000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2162564607077545974185143879119231793354722720483171169995568802644744676222042656703970047641957193005401445917587695771121446502159514660214766361561599591409518606850103926325216829522320883619545144182001408299464662890420978047956925928698129 (-74557908214802725642752149/19328500000000000000000000:ℚ) true)))

private theorem packedTree87OK : packedTree87.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree88 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree86 packedTree87

private theorem packedTree88OK : packedTree88.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree86OK,packedTree87OK⟩

private def packedTree89 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2237628190692876473655422117760403344520772940290772477969109030484642086909185061587637445169518217661830766754212227997826263330132595283036997450528765213941394972643142844998596481185120101631297302013180446259024806645194814146263418463093018 (-21034172242600908094525631/5436140625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1300327828270872199955971854170663762855685474687849068467401419581939715288299573165401792431475710532865865546795401142681287533059449362325319983207506754695622695066953980621562283575400739131999033597788157411025032884608924907094605162995842 (-219952167720258654324095749/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1487726226831155280010319674499287393646288659427186420820671287563528546688693717951279765111835787212655506848679822067192728891939565926789117727910516774033801976734363460326216757579776574593531759808632660734333282389037371462554270614397197 (-334441862525743153014928733/86978250000000000000000000:ℚ) true))

private theorem packedTree89OK : packedTree89.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2496944354731259771686891735239597756655101558272624705531690417625640755612460610352385174272535981536113476557902798821340894981538333110591120445628648530735972626637224586049409388711846879884988698760922309823419879342155852249644401247908122 (-133814292814834996315096877/34791300000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1789334090081559682174961909648768973775539852525265157624569378324915167777774966762487925337622325142573454207719390146842617039028705498448508305809406887000746461367795698979966130346359386084592861794508979818737353715869707046531767579943194 (-770422332839484875546161/199950000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1503236184683621968099737425015231447281524208741451015501554698686519167950416948415643501938001657472002798940745504634710014781985710025392477362260568036406355239325565073071558659008637433856032921246256627969677748947318822337251916632805505 (-5195291363305862511870751/1348500000000000000000000:ℚ) true))

private theorem packedTree90OK : packedTree90.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree91 : ClippedChartTree 806 28 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1411727219769230761496612846113351919631075485651148846956026342619427023723901749619168813202342904937275166377964783936789208205417992401690153497151061836787484083473651823182068748583356505993235577332599835076737325310359409552808937525485840 (-33700843246506450954299117/8697825000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1099026749852691490249829515899117584955679282838298312733816248954152335655599365877659597048983039199495818023083519539127331904596301474089017289883494670933562925159780108098001758337606051662469779123729484825147756194119172365353760957321489 (-336544948519262073583124393/86978250000000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree89 packedTree92

private theorem packedTree93OK : packedTree93.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree89OK,packedTree92OK⟩

private def packedTree94 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree88 packedTree93

private theorem packedTree94OK : packedTree94.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree93OK⟩

private def packedTree95 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree85 packedTree94

private theorem packedTree95OK : packedTree95.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree85OK,packedTree94OK⟩

private def packedTree96 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2836174431711609228743975965669389234312881755713200228278755617197496614427450917798511812700391858554203959936246942474415045932421942824681618086685019112572751719096475241664782922042499260436662892025236412758263699958162500766649608634872090 (-667739650597509495809204137/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2757886264038559666573070369293019157923317018423794095061148559429190744160681686722534280432071461372558159573179660522174510772570058217109327738770519574860815027316543441033253693994869370522067875236492029494887974766036916492413969508016257 (-663681720913390231989949529/173956500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2244174383627699645045543605518534396691725199472413096058915379701190056053920968690098719752276541046335671636673165099390764521398828316805227817841597815315860799701370376987945934908630600064841904322316225982988062598178801140169489857360140 (-668343169548691585939801307/173956500000000000000000000:ℚ) true))

private theorem packedTree96OK : packedTree96.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree97 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2094589305132885800990667493819186566472244636309649026896581855881400582724959006995646989814182233232492444955211290033340125338960159496229966978746831488643497547466924588110534729804585356638791407629359538551977881536456573891446267229372545 (-3623789677764111807261439/935250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1140017092279182935998890308613170478839829670345592053874238926907560012391570098679251799187017739274144700206638678763328462732609848843911871712784923601222271224004906097305521202690541337190454125919216141128629263394843049482271959907545361 (-134896154641500313284047681/34791300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2101593142652027979679354803647896362533339721276093827219189551987310501242963769997518067630998728782204604571487977053639615595603311139805176830002015177519792515760674253542198192009614191701398304837730259842193837075420977926189366756884609 (-66770585040042898054419847/17395650000000000000000000:ℚ) true))

private theorem packedTree97OK : packedTree97.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree98 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree96 packedTree97

private theorem packedTree98OK : packedTree98.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree96OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2392543304849522502698751620702187825820082116619860668529590687221829437811833638283244092946246657339107771770092104642084746040861669128154946958575299736352291209972201984019358395826426553549917805553168570343519513144347767562368244697784449 (-672601797832192903302533531/173956500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1911191949654713464557473033796437626429364866964794796140403814610901454803977225192088803789783245379216013236582596799312367781421870227770867499866031652163579514123514199752673478655368506583529280105575482577619893470365111894444030549459216 (-4463089960053297434989/1159710000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1896123877993081717175828304309675082340164745504342833839499087058085425539141003390736013348364836977902164440936906303539662514630447264972057792503136853458967914484847082068701273113906432500505184027448631859400471091233855985206158286717201 (-13390748736146198022889/3479130000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1387600676547462858309357939997620026495225493190121772563734244315451594635564646949982516388379293825019211833925043668314619552511163225872555722220486164864176739389170679594651691580629101573540028923211672806886381811258099482936259273306241 (-21825169660745924191475051/5798550000000000000000000:ℚ) true)))

private theorem packedTree99OK : packedTree99.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree100 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree98 packedTree99

private theorem packedTree100OK : packedTree100.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree98OK,packedTree99OK⟩

private def packedTree101 : ClippedChartTree 806 28 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2084849550035615587842112087745798951142425378866560026639971137761334353665977786605501383589850906144317617575661820675496536486941197235920055668307873096422874043872602374839484218729570305518820547177978143359785940487910024444564276804276353 (-112281422379233616548891963/28992750000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1178841502126900337731278308410799374448744403577577006881087110522882472075827520380235585951140748827082945133491471639162108330548790973359835453693218725939423592767598084836444050949464600299357935900079313280963277977615168312477031392989456 (-673778359366561026033431171/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1113567371153909743282477605225732021882580546310966303036999871936938715605158182577541574684827985989398634298016767905990168286141809040018059994319005255484354598159815067178298182249175892749572117409322446194214737765678187962804324394594577 (-223689772900794570297265661/57985500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1389182793206320768212175423009021079437802069656164915420046156695673470936061505983631283516315732374604915519074384397815809164986430974084625399560726946875804636654997582216196098064499523523885553844442855748251127397420996562242267840061569 (-654758233438445708850930223/173956500000000000000000000:ℚ) true)))

private theorem packedTree101OK : packedTree101.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree102 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2437305555502788376925136157108390656423056674612405621657131502209031250665770381485697689508445213113211648013360710714986117407903136996956594218009496044236898299625333531823189769902765897905017252246010424927748931739658803878790919649304858 (-74840994215464780319393499/19328500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1943183233571542720765063169423112217871708636321336741538699463200129975655430945119292938864755643024852300572047916423541507938753340573736047830628980101184446999373424483450529349368310255368969100443151694600581937069435648151728362272469121 (-667926977601768175098205841/173956500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2007286398697484388862037297317359652423227902325226271077609416452107221398341584530330566747047777354003848372586402594987811240919005063201494049924945865625058099445902721463983830375448295600588341420209469965827538526951712086917317116461185 (-109912484502358733522367887/28992750000000000000000000:ℚ) true))

private theorem packedTree102OK : packedTree102.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree103 : ClippedChartTree 806 28 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2167267458678716586654686726499712005488326735459643827322318728287805397924836533429460685201599280386389066659660141958589507877625024785152534822532949397680753083049795098090700827518946326692643752942735617254317407272275998055689310935716112 (-671019544332090510517323233/173956500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1437048118982425083162869707934072382192717180737307498366089449729072967773857148017497909813627128717358383811638002417115697275667928384893041728118692643278068704638760633348854295350961151029435659803005771384716904365355806915923606035595537 (-334565105661996158109133543/86978250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 811584275810068409166004849412301223875493551274749576738517752037782254094301322076659946445410953486212298694690459663665649545625226958570087948516195252793790404638324335496824756763880843090386214225708554419019146547081646316862331470778637 (-134506060189763819170932691/34791300000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 339591478871805673859120046073196779159977478659127414189267624145413473315513997412871293613015030371209261170888720374662024821873301745536465077887837605489086168367327061478506609429044242111754232360404991466319989906129301139296850338193537 (-20768361980294656597510799/5436140625000000000000000:ℚ) true))

private theorem packedTree103OK : packedTree103.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree104 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree102 packedTree103

private theorem packedTree104OK : packedTree104.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree102OK,packedTree103OK⟩

private def packedTree105 : ClippedChartTree 806 28 4 :=
  .split 1 true packedTree101 packedTree104

private theorem packedTree105OK : packedTree105.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree101OK,packedTree104OK⟩

private def packedTree106 : ClippedChartTree 806 28 4 :=
  .split 1 false packedTree100 packedTree105

private theorem packedTree106OK : packedTree106.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree100OK,packedTree105OK⟩

private def packedTree107 : ClippedChartTree 806 28 4 :=
  .split 2 true packedTree95 packedTree106

private theorem packedTree107OK : packedTree107.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree95OK,packedTree106OK⟩

private def packedTree108 : ClippedChartTree 806 28 4 :=
  .split 0 true packedTree68 packedTree107

private theorem packedTree108OK : packedTree108.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree107OK⟩

private def packedTree109 : ClippedChartTree 806 28 4 :=
  .split 2 false packedTree43 packedTree108

private theorem packedTree109OK : packedTree109.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree43OK,packedTree108OK⟩

private def packedTree110 : ClippedChartTree 806 28 4 :=
  .split 0 false packedTree28 packedTree109

private theorem packedTree110OK : packedTree110.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree109OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree110 from rfl]
  exact packedTree110OK

private theorem numeric310Signed330TailsG0S10Grouped4Support16 (p : ℝ) (hL : (101007/32000 : ℝ)≤p) (hU : p≤(50603/16000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(101007/32000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (101007/32000:ℚ) (50603/16000:ℚ) (50603/34603:ℚ) supportGrid310SharedP50603D16000N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP50603D16000N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S10Grouped4Support16 (p K : ℝ) (hL : (101007/32000 : ℝ)≤p) (hU : p≤(50603/16000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((410050214497/173956500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((119689103291/104373900000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12455731287791/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2455731287791/10000000000000:ℚ):ℚ):ℝ)=(12455731287791/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(2832609123761/2000000000000 : ℝ) := by
    change (1:ℝ)+(((2455731287791/10000000000000:ℚ):ℚ):ℝ)+(((853657165507/5000000000000:ℚ):ℚ):ℝ)=(2832609123761/2000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (101007/32000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12455731287791/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(101007/32000:ℚ)) ⟨12455731287791, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2832609123761/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(101007/32000:ℚ)) ⟨2832609123761, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S10Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 0 (by decide +kernel) (small 0)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 1 (by decide +kernel) (small 1)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ))=weakerSmallRow310Rule (3/100:ℚ) 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact weakerSmallRow310Rule.sound (3/100:ℚ) 2 (by decide +kernel) (small 2)
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 0 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (101007/32000 : ℝ)≤p) (hU : p≤(50603/16000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((119689103291/104373900000:ℚ):ℝ) ((410050214497/173956500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S10Grouped4Support16

#print axioms solution
