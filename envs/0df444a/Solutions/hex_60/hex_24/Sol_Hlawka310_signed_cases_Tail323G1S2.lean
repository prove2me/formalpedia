-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail323G1S2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T20:51:49.572811+00:00
-- url     : https://prove2.me/submissions/06bc7529-dc50-41a6-8aa9-9d448c563827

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP127D40N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228906074487, 10228906074490), (10459437079559, 10459437079562), (10691579667199, 10691579667202),
  (10925320797337, 10925320797340), (11160647726304, 11160647726307), (11397547995876, 11397547995879), (11636009422886, 11636009422889),
  (11876020089349, 11876020089352), (12117568333071, 12117568333074), (12360642738722, 12360642738725), (12605232129332, 12605232129335),
  (12851325558194, 12851325558197), (13098912301143, 13098912301146), (13347981849190, 13347981849193), (13598523901494, 13598523901497),
  (13850528358648, 13850528358651), (14103985316265, 14103985316268), (14358885058842, 14358885058845), (14615218053893, 14615218053896),
  (14872974946330, 14872974946333), (15132146553087, 15132146553090), (15392723857959, 15392723857962), (15654698006664, 15654698006667),
  (15918060302100, 15918060302103), (16182802199795, 16182802199798), (16448915303543, 16448915303546), (16716391361203, 16716391361206),
  (16985222260669, 16985222260672), (17255400025995, 17255400025998), (17526916813664, 17526916813667), (17799764909001, 17799764909004),
  (18073936722719, 18073936722722), (18349424787595, 18349424787598), (18626221755262, 18626221755265), (18904320393124, 18904320393127),
  (19183713581374, 19183713581377), (19464394310129, 19464394310132), (19746355676652, 19746355676655), (20029590882679, 20029590882682),
  (20314093231841, 20314093231844), (20599856127164, 20599856127167), (20886873068661, 20886873068664), (21175137651004, 21175137651007),
  (21464643561267, 21464643561270), (21755384576756, 21755384576759), (22047354562893, 22047354562896), (22340547471183, 22340547471186),
  (22634957337235, 22634957337238), (22930578278854, 22930578278857), (23227404494189, 23227404494192), (23525430259938, 23525430259941),
  (23824649929607, 23824649929610), (24125057931830, 24125057931833), (24426648768730, 24426648768733), (24729417014337, 24729417014340),
  (25033357313047, 25033357313050), (25338464378132, 25338464378135), (25644732990288, 25644732990291), (25952157996234, 25952157996237),
  (26260734307341, 26260734307344), (26570456898305, 26570456898308), (26881320805860, 26881320805863), (27193321127526, 27193321127529),
  (27506453020387, 27506453020390)
]

private def supportGrid310SharedP127D40N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP127D40N64[i.val]!⟩

private theorem supportGridValid310SharedP127D40N64 : supportGrid310SharedP127D40N64.Valid (127/87:ℚ) (127/87:ℚ) := by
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

private def supportWords : Array ℕ := #[986453453536828632044289551499438024289345887313416786153956089700195976312035271518716901307146144689502970309269934374872096115588749241491792931738284008891127432175867909088723687261482652860969631425757594929773118195875958747146194229987699214310621073397216090655519930078084534640139539229413365208383253606379238413119959381558955604123874326616627912801047537196894890969267866742380536102008016927047397,
  997856362059826368256307390220194290559229075168379310108487745851107040260829433583170175741310000654814076019828498934944433482693416756478272354884598263319265114991445425398332130843175201494430858318766331529326891810159461810462011081319976049306718792108052084318461154611547596722925896069943673145915631849048451008213011499816326440174997334446536471235191127103451463474743032511353372872194192502941152,
  1034501384263649445941148582188708066101495576096201662019299356504734123807827988283509906455714401402948722993783235206222193215793087479261750854722222188396324851588915989577399826126612247178051659965842152621350267013895766772045557613904841992660243336866045566692322838338606793952236615883673979313775892923889531740313943898453432015036074118516037097242646345406613512495005896368821714691844294383407389,
  965497407688163315611889705307740901963640691874972311570160106130727632514624031014445635528541364838104388008778550169730850924411080816452000266777795312614411369057933466777366716494900433805683912807335167885494570872002158972796310955463984253865104629758208971213113835213841056190798767716123073684869709778693696839789116696570780488001645113232361078898520901778807191036205584538732998025078445730851662,
  1050071370869484128135311872416848298756787733770411971825204786957903357201084641346449834008483986038690239912279213614436510339840752789649401831363435786783379054083571492267420258360606553327049590843174560677300565204695193052313587022403082338952514508575584824642826451928230067947405954840982048444610872748768265822342298074884948732314297278913155571831596107046244907531305819299786336062007494366117808,
  770139265557148658640942073506312313167562296490696827856607455175582151708148204247747148637801266472659344593452283864828118154461412279113978166194609322814946451218794000135075123183122109797607922118390841112218388124208967455703555639784531886811092543304213713339763528232546186110337789988212766402971730989076565668835861755635024246293530666475008302880592859340603754369465577743428777308996950531466156,
  1078713118087541087320476419346089570228391464132853108055718525973837272101863945125830715720556301759889058600737934418406825028559747892205611930544715312269347328600229067775982794560117594884964945808023727909450997822674165719750003228616411992137878656832267385768156763698480230890894035621995366202933340930108750219802602268798846635920003876593102213412249692493664622720901615324999250658485609585540849,
  1124367911918539181461361796284039397215981658396807587737922313294985795610302639558306097427661076443861344161826487323811863491941863327781890470520361294628605951605064029530090693803459135548680489542101856314662164932287449969620714622082420351891655676680140618238047346693097029081865472219900118087924984336757061023747683782754234125138602711794665232845857046114885488044346563476022158492996011313744090,
  614725048982747208713578706402515656681645171583586217521873583697108751640610015350080393409905202482094179321393541738686599841523254216943697598254085923334719931541403780652783207933731570739432897513307583009598239893280249969898568619587191715914740272714248496566688740400824241529403503691976514072173940734627713892256539548768578785084847276126249959995656247505695336978877614271057649936111581691161962,
  1029203946878299394577018868188425947906648740747404636687260910859947680317295417030383643777000674327547154333509514260307540644784631781067063115255498065758048463712561075948157800353139813115545160496796422060680463604299638159631561108443885475909525219435728798144162505544974869013898493069049581377863497933570028324899342903709368612408798263821221031083341489828266371198626363301106512139975946269598170,
  962130509421183870482960242861291850755144935552567798588710224739390826583058975346439748962558072637137502566787007213468425528224919967274243152610698341915480005441339882058116174900426258672934754612040167210154240122519047818411056001875988874543381715202283109909685778627867629508112884963337789430824455056880260763282179110893990884910463238087637692787957565312023769199724952611653285203535269859231510,
  610688292789869269965760589275912026264797904435275357005949826097566230903855128112518374027989817779659617058488303429397780760078265642310630391248490980205020683247420255877298007177370860805334874213485884884570939876943574652317839573503450756226068829248818801736177305255907974158227929915673067689194559850125241870849371166888788907150210612122891799185775025427082830496199032972902899270696939374418187,
  1038379944331981239827139135722129648346178699560049527851755917996475824209005744402053550096952013275359557837899057513424291797985856658315318711511904065719862812677689195413504938252119261922859096844351191156808010407050549040002060763066181232749835434237935769681280139157467686362571911671922948794257433084470130776483395566975923838596105132420713601593500228582092487438658937221700781915340907085638950,
  842437679704275396952612067355537772734493606005551603542945577213281459257446235081339783137922313317846584895391590941591396912031181386274957514378318974396422315400585363589688737331055627983759116993273830700723370196036861117403889912722596005338011803376271811956244687081612978769914046689098088621623513408206994369939295438805920491110395814161473738340600269713454060550282745575216568112838647290929557,
  1161196428996082778192032926485052280678242239996333411613623591475071239133687432016988035438385688189297018461820655205916118669093721472943278833487577157033519401610233971834050949705081376315488320529049952338563693494284171483700643966932443132386978525401003985040859546458674713210371781781261602152057916568792795797471925392888144534983222079707470782988522462113172863563403525403957880592206105710717913,
  1113252365558232356173633744829159042207626007229076338582081352902007129461730505442556220319471547616521124547999769183605476586896219732034669860377714419243354823012393910337034920440996294143202454996361027530536468821965524075384221523167797814397511447480453719262176475027370802363401266112676384461299260704133024657644042936228073119285161527692283245718433176245822121593683114338409230440174536552948721,
  1196932246153472926113563393664752099701443607473667280231080262612442690955148471822971278430578143343512507426787507054891510273319901120753426596098984418141135519022414228425620306492562832978700727017721218379644712976577791811217585709634089990631262199188958386838948470959055193083866340480774631539696765715788027266951996621541490620288140297093703221904753445948657199055487810843470784493277183135198158,
  646176639258258073198031373984764085317341250228935947366440767885392069566387297073791511238139962223618253756248379712473439065197404064172639430460817909974570021883229847091608132644851183019000111839008021103816299896138649853025361100236719123323907802303598358588683595950397287451233547917039512604837384552358645436274304318537181929132970346523505933629062063674616670484258251392127662803098411317063752,
  1074138500292250246646224195666161251288310236306891615480424299266254231239839238985921131437882240775628013751669506916613445210311796870165428146005539219163806803197509136240742245690445697726608890753332296001867521855541774137669865486714613459378232260727943457009005569006908656467416632742088643994113081434678165947150458691986157130969443323969330641233053967052141961214862364106118970098710533002277392,
  636740932292543373263725144990020465133674220599301405554739391551348272637779595201225083871419907790706688543199140769370227052587532905896779728153648192098834971238785244816948441204662368780985554096210800785190108712203190583187109661064522370439029268046094011406645232884757644219796439450639613454733651684731618135481166796654841106953059889681740072188449634202940059125177275344804140025855401646342508,
  646063710837265582482105768131552657015890351734210583843466436009364986594825810072207198537582969597965322349373856684621156413056549449463839207304207089718006575128656861889347338491300036397220129098775190645001355274738702617572422927815298071620525298240676357961053072733418169266906524024414780770701806034460983222191380826244062604651114347183168961674145204659794554180810338741204212631689096913972738,
  697190289281635654686003091532464776339217462786579844113328914769883370514947111063632892546707316215358580445222226999127447167234642249978176511138218983671367224695914403023128898443494763680370575654446394595390238938839815965203360050210972909592943037032939340700373877094677780845306679552249823906178298453180020251857267951531184534796444507356421124957397282166332008682964223375880618327140770208259110,
  1212950770486659787329091237282733793998973789123637427414881728513977627242538067327256376492433506903355678227282743599503926673896920946837702777716414141339176738745169591905804858374341983233684560535407266679803835807590102115888761739197352936083556046849703306030248594320385443156713371204038189649475673628276751587562995287778052562532712188406969892170380502719562370327431441501788609416641444535930655,
  1084768357443188725206366589808963475854707967740444182832939803693925461814991108991621981581810167124702867169701854290379894394629095561554399073222955376797892946697193885646884448649882156067117633192915859025643300920015597598098369675539095527513231069665883492393683602277697777410536833367427897890479478070141296857510488471690494372839401860898188660102620046510937859635575567196496325427000923941124551,
  1195976437204383482711180644893177830071270193773918462127282483575303207192108475706316718184320702602881777266466058034749190488049153372043430082767590393714531742371188760474385724429164263612124841378953332134175483420592251946777599445844488994748791423850732149028351901870077716150925880747491254101423706790536548965843098464682814506286114757034105700614248979033421276175594198011004971360610214791318163,
  779339907324044608970860407793029707743197665811192989094390744047859527117222896557804522454700352809924654952940456023380016352974212420671270255564040912728623738043502537016765004753411865024701071825399476979477520784654087901033949662789424022898179225800864236102848752163772003436637764132723229274130701608411054936395316744015906700676401478537499291397390978260948242703222879674324298576168823458795441,
  846652058713966942541938159598483297690529962170127913917590346705332518937596991700752539999046362140143529393948993947468712038603982858337191573949029960040879848200840669610675831309707737230442449316606224986290061142238248423676676610666538914984848179234609862938478756493712730660302169181427658694123032785848704968031434962875926443610219522501106977529334551994617170177987114570750500677603197829520893,
  751498714702066083136562955204342078004101657048826199410433719563096474017593131899567701356996897183286742932842658679032286156367074000011807611514284019407551087378781152423951347557351925574858176624548534048774939125773275874775023948971707485450969106352325967157668509378877022452171174427255600850747431079256306031728481891972765561303540309239671304471029462407693269003368478852208216634641402628552487,
  1005156603539169648075950610940967215053632039367150960677908209547586086714851211252870976911166010593210603434849216156155804103312383616107404281091037380208560811737604823864384257554125038060488712733063279469766255314603073460331844157650322072988411249324276290392905589260762735619506818517429484002449144150610407392079194784285745804265518782306433281048070845147314146590474004270379348662405491059624167,
  1206716391453341746936638394669763019552715094490873203352032268268902259839221620582646439764592399128149084379113765116712081561545462663096433854364092268159159702551625645926043354174251109389912671961246556414514665489052732901389165481448606907774077629555828220371567677882340377977260266674932730513507946849573307059320288232305928022872970249337038299081641447475601652920444957090623186730087429355089321,
  859627965781849398195188861262038605787633166780030001884789001256313018379805084089427647915400154257011600374995186844557554484979081630362252838006980887584186454965734469194966417580286095843318253618564409055623003523023069645012518828082026944174251574076167680221222381308370069982844154997479132406906914344407259838854035110096400314054333241176668072591294770036926128255708031224555350401256931653856334,
  986258788454578394977794033309215463896827973208939359031278478217397194782081632066818071158047206676831590022050283158407614302230492994415493818362722663607977019959431536448145096246725129666411618223978090514431100060788008217125922136460325637830231287151520389193442331461271953202006287663522834869016763297961447117367996474012369139499334884660234534124598550298401809490021506945018922679158407829726602,
  196982595233976786600144255480826219240426421759395951751153895213737406025529]

private def model : ClippedChartReplay 64 515 41 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(37764899217/312500000000:ℚ),(-277783563/3125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(37764899217/312500000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(382619428119/625000000000:ℚ),(633122033297/1250000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4387695962519/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3698186634917/5000000000000:ℚ),(633122033297/1250000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3596657838717/5000000000000:ℚ),(658504232347/1250000000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8895152651119/10000000000000:ℚ),(149491738931/500000000000:ℚ),(276256877347/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(273719829389/312500000000:ℚ),(198207849553/625000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(3583033165853/5000000000000:ℚ),(661910400563/1250000000000:ℚ),(31861738671/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6305305560377/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 515 41 4 :=
  .split 0 false
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353942809121484111329020355322036829953485034527327409044821746506422804884980192437225669196764996029472018171658555530131105273241554796737838696011553568420844915910148594218521244842888602782085157786119363162594889910884336106342224370630785 (-104782823323216420724631/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357316173251237335963348274406707444342538885237971001237457709602701652198196686964152872824418780230053117716815532313972361603146043870416819090655902233555404403086432802545144961808567960975762683365174367150985634524142174951060204366938370 (-20977642941532009871571/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344923564240004502571460311611904749428621464335486785104856314457297467979284650801344627405640608843178465036752901834260093958160618722437141230441615703770242066221791442699486295740762748449284723151896268043254156457867790986211053418135809 (-52250523575781805050477/13562500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353942809121484111329020355322036829953485034527327409044821746506422804884980192437225669196764996029472018171658555530131105273241554796737838696011553569145859776558097665205969246540165746183460305491700141206896258128973983517143389529997441 (-52391412077055387477723/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357317918395639352647133190587583789056282019364478187473826900953765771788467147016181324253487170196810672044238510339207544560318788138440668998376357197263346664171201243609798905676066401616395759883600510423769778737554655644656081027023106 (-26222067161483697553473/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344923564240004502571460311611904749428621464335486785104856314457297467979284650801344627405640608843178465036752901834260093958160618722437141230441615704517984392368803301818540719749572810528135145171434061546847463293350305756174337620394241 (-52250523064764959812977/13562500000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352412994700834985986433799143692140398315522566979386188918630068043080306898557320827657571951440521609866514484345467611130315061797812630951981762320298320566326376024224590951352637151751644517389419094721906056878065694372016972099402154243 (-26183757718408918315839/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335357516128096862194731757961738599011856113511536335487767230676006141292902868790480979884951974648127563000623047533985194566523790230478476502544322789399875506303498682997951837921427721813634538607883459351416800934897772515352156174463104 (-104202189464568504279063/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352563832480447283313583853478777119517259677783785115426613354249850102978654809942720775796005268645578956678716367170357268127830183041062638121169006228709611970357095978835839167257716952988643735513797505823067169678668298104485392062693635 (-52369871952269995513041/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336204275820278576171562176789507671014778745061894034244333541318230952344577294163610870647932544704823233549175344694509552270478154539628991670859432456128637828560819317553090389787803107699881891821692363161485209786694761273728780122538243 (-3257145095413621626939/847656250000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3319536219304863783779615605961468212783638935154059212844208108344393985736168504732567605337511916623304881092235884318256504340735979108141871705375686671476549363738565426702965184465695529471208392004330658302125001478121727530413475768000772 (-4148316190592387421969/1085000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3353624880277079197080558889566632021167377051446164857455089994592133198374175888423047951314935526363029672831755379146966455461806895531161660082872472623069026768032247625497318638491137719790491307301190491673666660148893063261565894740144258 (-104772893651088572052621/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348129446600994026933919212798648277325985115499012885536591879321004619915565725998634883875732962434240946267686142469701797864894352062154860392449596703006046253460319003935100781904612465374923733797222969506304755845543631937014800309481602 (-1307515048356910792647/339062500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298080398191984176167897434201567911226263420655376626136049698252104614874993522311815514463040266398397684388312938936106516064547468912916674870913503063005588420942723431014645867930771752002393068761892601820353983527883621186445808903733510 (-103037589223570710963249/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3356101656934923750432641571628588044225044796093263482940877314953066557283597150995091069827183639528913504202539743737215307895464282184156674498536075327623299311142339873256496181944758247996027791219616526515819062391032288944915324380463367 (-104850270023922870863901/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3287915192517578710480339863316051878834463447072175352667591376740443968970207208142494359918157719285311007836337762023889057144269035653671175436671294160779338145281029831236886052421558091573274273661438481682917416602264111750510947713441922 (-102720010099853581806009/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3356117832079309197756614474741822826175856040252693279448323589540717372383153603772909159469449638946615399732130408410375617370085051849028198024431201005007748954515838721791655272138948507260294659588829128822057696837141256299608671173034249 (-104850774682786832515503/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357749984893344721781163587404018745164335283656631632054789797574182370947419210902075576567854237606030128612871118983969950640580913279097006786061380476486136387858044604791581193737695756910137779103520619233237518540835078183731857826595079 (-209803543620653118237/54250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324502639804652686085150153633457114722357176854004454334385040579875205926489616430339881513549762167767298368887299917743363755732597675103932375799279084153085321471647044146539565291063211006537736511069767470002285443848114538079373131858183 (-12982883099788518855801/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298241941260393382573744907717501301769397803174810635563478439187754584264146899881595857284152643245727703258441516142725115093870845246931624399809606674050688593262115532439807050171639403568445837155930374760075746365808465995866513379078274 (-51521318514638200558023/13562500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296976685521754316937919184190695624689878641057698990814135725495757636781813018966245331332892559228808695770587170055712734375505341851510038995272794784563610418722006068882291854520390296338590557326774086394936193171389133537346878229434497 (-103003106550639859826103/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357542495037984071906982786996632461961063028547329913566620894818212359608599339732568617371913367287727047149647591890657498063481351989999417926392431693706512441507741112012128347281464306996505826679265955659846831836364160171064884804915329 (-26223821288451256517079/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2797332648560662427504654771070780161596207016126904797945051048745595609520262199965928645738501626185118039171812896583499582153998315602665551265350965624504602347237453679227125778356394455073779297244462240774567808398899977516445990108475522 (-26149626304423830027587/6781250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3254953608313039065494143061463535992205562594973908713906782197571616208969691971188944433607553452432847590717050328358770609673060132797792439942029769323319053497037803063482366879443382958879533255647652914100186157718103731541485026590146825 (-20338047235809802956141/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355801544191580850614955689044128712277468878409399979656689861966280291955843924703195755753637260493850078229193533953470945257177725449828088338076710886542513876246207912538822536421104756893848533341810810851947426573964226996344536987554057 (-419363579129128620035463/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3343479235848138445767205018857547200544162298394797962983466092492136648544607663815893634529264684620339924239437873735522143014395259586444628943074593511605641346452317014056563663534764840250036664260563872229817604911878096084544272107651337 (-52227962173410408759501/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352646765909955979416763478158397152692214832565147154057442900281979972119394905433857295505677675153457367737198328526454426086888003818207612662659177453659557480304835338032902205994114464877388229002905789582967255260905437773592029018013962 (-104742332555763903893139/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318118875533906101941542393713718576522811689935695465701940119568344309418795935212931285797807420728199372094524037104273978197371663870763676758785827019461093188311396008654599053336300531534559843119747443121360881829301428866712004079206671 (-103663624015761577433619/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3309171207619853749374777205145157986537719854633907216137634321142666593675731219074907825676125688844063745354664903017839091450599476235165783080642376983738768935351474872510147501109676345419815766430842473081772321283867072627794279691272466 (-103384085890906173019977/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306790960889698504754204588310834577684634983894500127275754940270688173659922674558962349115885306922839909542624744824261858645660405156004567816912278331980534780347562544318224748617097782667922500466443282793420239025075437513891168681689363 (-206619442981142956507051/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758509827575759476934066286324609104759309140368220062020943902663329228499586552617745011762465408121867293099789505005756414783481907444886234078419688339669661055286625625395357191049476484443974999208525545403100303263088023991535452646027540 (-208952718953963119188689/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2482702048935118622367494309832503292492260632545222210833554003310805617287016696140530106657517416934237169132536623329740330113841225325899672434137799828858971426691353144603057197214333934869555579825912257485504508929766198937098400440676626 (-29633516099407593534953/7750000000000000000000:ℚ) true)))))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3295265063520083016555259203880174548609772946428634725731076912869109922280454643870418040864530805384887110380005478873385535324901159321383950752366831522610004315043359786418220407082569448805975781738438179334303072714268890778641498046628111 (-25737408462961096473009/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3326038288737931292272659413695594339870071822494509727560328617449675799319286238538259795978205867558808112218234927127525143343778811785445973891251783768632724736132555176406852777279817780898611259625638546620455758521154691599785599482941714 (-207888548303815798627149/54250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342325408881936585274562891718717353260839321057161360043456563875904070212749630238925102727433317307012509423138645499096486039039542362255699195692960381800872110457534329731619208315912872272398383650698065238582951943671464460516889679184139 (-20883976113575839152699/5425000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3303069922319906425840691630507984113767556892858800350006937452056013245728178756735896345698147910195214362510204480862861736213975202097377804154729426442448607850649600450440227878619821929859548425934756522719282421281554721835848186192019734 (-103364390216651380044791/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3023365366463463463272554037571805621150787998756691484970870066320211034810793194219806721947738131615798392342769197956350274165712042100863875175241571000676541620940732923950771581682839807907720752731226479875134814042084432058986548414464280 (-20803365097466958153573/5425000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3342349476246530309921810801224220438639979840844130784549745939078081294066154551923638013586536895617378161380342411205870556110610205095901253887260806094959108296986578942622500481083452158750946849213965478719767950785196763612839332129112332 (-104420626968278074070031/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3196099160329166437915442330054757242290456207417134157864294346719565505021871807616637828812025942714961230898439621859739720102653192739016732354772429515748624036210515285145993547480370070413853950771511782338934672864072718355857819582304540 (-207836851190219275100501/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392969745210050136628164026602676060281946687821427109047749624946289530076696828274324164925712382999026719812113603166183781921901737399620477663120610839020238395282661653032953953663708157730416916681943020753169406663648763575215330251063581 (-14922751795333097973287/3875000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3125078346980013954579308815360917575443018037789885058510789397003017038138694982905870413274023315413770953269445109718348061443765966206655422322506312478323998766480184742358898537611379803310856446350831468230690459374902915238494236103680131 (-52305524587735101128023/13562500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2575735202132982590739790199245294687562448939586633946890282474422381157775606225269877657089196628919702764221466142497838192042565072307681165183271009865764942730833620643099509763944808686143332996505841014061140629491664950401726185628004483 (-25889945430591163831851/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1620664216590313698598876535584900718995331936377103189258793309266323862374351952738226109827477409515230717096353134897511361071906348830530587047335520702759731976319148982739794307184658259569732586743514393683902523659429343706353718571163779 (-103489854767391526880913/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2874374757083499558008777151482807072382223587747492673656455360722461159800104399826372724329815007789185036231996438144061045250073027118649268127512578019819934441873133755372704910394497139343028531519134498007807006254821085088219056650997891 (-1487150948888598714917/387500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3133379530057253528225900535025118568433939258812461202222723146708980100294886175570242077272052371850513459195401210043089189261165442673286279042385502537571410605258435121462799802644199899739648804122485803828766245342121981871429775536087324 (-1297452910083310191123/339062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2008782925139832623937420841124713679246861463354297857865668168456421188063886926620300499323937481902883270131921134689230246360597426728785825928769362653041133820536625096942098558305086928154594494624439244552724296118664782795406025781342497 (-208812591576887379610233/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2295548517576724696483248332893998464488410075574574055905212660931348278976873706138296115395513717197666341472810249232109929445638332723965322879169769729657643137641713557646549899967167320241492993230184641932251047669277333827146452864774429 (-416011956176048761003729/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1435869886041521253250960848692456682204456686709365169562613436997092851901009966705434572168541665446212765640500098219591764118901870575322140572051346968325977237336870089399808658614960086627334822557236309582091736866899282830485747940725026 (-415409127170710190133599/108500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2882132575125252981773820913941081867488962843724751943437287740293393145763429780191278824435478837422392185751234722718520230489765984841046433307800227192455864548163530174651124255729880762605744028539212003794436627738593723078538022454227075 (-14881886659241430325201/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2344033812413498796633090016320245848057293896421414581879410428575590443116358469935567899591625874782367345926168691878221749197607655717235890382839895278468571741219279776799577066869607317018727001848950210461220175839530699029368994867490947 (-1866457621912816539231/484375000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302698493078449407160907252655237505126762057414240926854473306217508123197539523564559671965355834158841615939116566020460413832524874243313628994282837239114764659010359890704003864898691374945015112978662656048304935640460978416070563999551766 (-41272746526437388219773/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102368418215126425959213428694701860601864938736795331812171178795405983045732414924008224432023528003637962694343677622641045785462905706089992641344283699754086428965697272243091748516907231818365807691256939132889667518545641467511805800317208 (-52033752688493708447111/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2752886920217507683143407573771520389723613977431015995162130749516164327824863349268478621564935587110011830142080955431007791164635721303471940624651000160265888368011174589731876698426564649845445148212686267211308631843245606301745611863871619 (-51319493020127225081681/13562500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313663808390938352124503580414994074910500911814361394161596993876302064858143241139558939169856383639066307421000167490089016650594856306408305343424525158393462798474232377753942520863564449408512036913912927906027155497454492260685407019323674 (-5928318627166964794277/1550000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3223109203042252712300904932094137538225319212692313282214215839150641616476702464256765625309584679335456590354413391715560439501710689950043351148220695705511052420400180065763696496694908781880040400490498095085130870803909458158681347143368988 (-6458734229394983838047/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2832441281318726761028398338650364364610176688298274333930018729780083023263414321882151723522164061900511551402786741055143440990354747195229816910801439192280968432402769109134720123497128404820185169590385704035450403128675832910411173271277858 (-207291769956415764597639/54250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324417804949153547733020044180087582233686551228100822272304530580788961692789296593988101657043688977660856514044932425880545741839271662935929901771190703759474601183019871851542338724297879853595394641091206724655913368140836028518363380301955 (-10386041379997916785239/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527256966014611673729010444496875617643358112862396128989336546980477093864707011699314346158161726210106660736821760499366076327304321949545985553122291519056585303980421519292603176365968311016772480026773657218736314849204625378995952854331680 (-41885183895868461680599/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2673712818267482865676272214264710228646642874188632141975396462686844989527727157142954624007798118491422225974644583922136420935167669696413775508209843972265089647997211736964266266920193482471144014037751605882110455282081445611507399684993155 (-12875465300450413467137/3390625000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3350666573998841531737991826359191720531239727011578169701555972212385302964557018005960941291392717691996740789603403610552170894857818420346562057214751344034953432807200133457043123530737335095410252727059982751408573669302966757927691895415066 (-209360940716896308661311/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2910397038053524730652433237081024321982225704645739686883267476030094480420832731649263584619044438735512375162117882917099617801393671881112951747129695136514628328206544964388305119602342440046025045254627194354059175597061012448672648255160609 (-208265191605888205237731/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1854156515170585309832165960853309274230183622952208082335829144505216030623946331675021314647188590247937257088200607553106221194686853709298547316504905367502632673479436256909372681609569495597024482918737034199949585959563798482131377426006306 (-207798450901898205966951/54250000000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3172249938785785659765228497617084510933680483504841381104833001959334203933830619217321183547874863235273816819093010554924310920466778526494020866565105307880097910088281716925959862097448503610000238173714985664507652046109688523869035718095123 (-26205531054472270344787/6781250000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3310325008539124480736113952934953009300605506263175063467822781959575997627453063964126707633354023622713559736321935019300214581242888524343671559476651141723748382122760416340271883671387628879365040380817228745624631995230277189316514602635555 (-103420131423322330441911/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1916865596435289929201745665575861656822972894788108575470328361441034138103657940935865701432937648464702143753009061116139547645417309941666314501319225364396662883283975492856854173291280406498301759531895810721775795520482338252609939899879715 (-415600514760437214288657/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2071964497739741849411793856789383675927794431017555390087740418127829598535433580320575496586395309076452163735352812599380330238809277410418993330960637983515988227116510942477177124377537158676329003903489428158850563858613426690628174585008258 (-208137159433773964058489/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3144138736001744741678279102391250375769604699476537318242184726005791151332826580178024360950322815291360774277604388723396280140828053944159865197421007497191540466849951174638578678909254586930411365313931534537754777258497109870075697287262337 (-20899540635843724611749/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1267848685329324435458155545882515879324831860998025339893009890472453947135144115692901130307075748532567524705804703580124968751422093422134135027867373657702696862695638002791648998192199379198917133365331478848753452781056106619614094974447892 (-209304881379307525010807/54250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2625080879207048341210037165014930282778312223101996153300303656293249474305599216299021730518144622307280418932733413947899214051637813696655498167655902965377796962626117403347747161376901445516665341255792085662100571294748759895423799118778662 (-418175807313116714640301/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2069481834475406454667595882446111680137746815941964130933651111687248050488137068437063291793536072829619888506726548032415381999379001071911800624670054795340094729897542862021531747241333718549538813691644506325250190793797103059406045509685539 (-209774582130204808447613/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1869664259033884536603273408204589091941847275768832141793494753540630021566816973262847008596121023343065052251132287822403132145068290095983275626565349682353877925663219056308174519945950436515037805993949254806135913287321329803365230953660710 (-209559467334001658038143/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1119536885028014212964950767911874746335408067350916611453567055963443694126951066192091378867041952854417494071897140598126087365904321061328781593181450020661182122903530703161471859859949121897748967746527817645296586799268782371235591290323235 (-10436755283926625681033/2712500000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 883134050241653706765557051856504833669854403545156495318463589835834899288108964176634559642577667068164963557235772472388346636094805299932570793058932238137858106833114519008926014991844962336061177540550884499909346201610577450081998583525506 (-13041715590059605599083/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1090436029086249964719785014375197899887743812829301731575942974022415661217130248286992682626970627808203414567249432596260708188221416436255038107226972204041145073955552812808125701487344144711532538201928623202347215670836259557715266145829159 (-209615194898333235334139/54250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3353220736089811260022462618626718215715313681069929824419221361587396153762209357666218801591128509782614025859926323625823448518337617392416764100667435697725567137252073083724773806145665498584449476223291305555521233209113687969250431604678786 (-104760266723186778533539/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2767473696681128580525098329014039770547689411796660380761080006296575567391197520946989245635463725121072793393877816829676350710299544146885368852892967582381127733811991452665420049614506781810685802663187527888574359490350538622840707784839298 (-41054312947098749481153/10850000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269385848332792247677869607641807637378153209581200453494381422576226028818013589606661501311671606037059765243279380903418841860622410473526006127609878646768437744407021158974500203333919295063312597249435908655792980280982884773900526927716648 (-206602474988672444739931/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2864440900253597394171717931519243377502203831932171401211697830844169159272030080792755288577923944673064610195464003731546608972216624367224033019883192563378690464897854299380200979621664108453712862990047765501065316923068189610393794438557992 (-26044165239877140016163/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2674174239656852106594643724049190880541606811209711312624989958108843704470542592492743462563115522085095237968099717767650141809917790403491160972688467466069690963438686131234396973455347501431193275243962145544753651902463550064832802130764071 (-416501545119930088985563/108500000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2351858492928100222326999239155117345172923765003385325528047091926647624149493587594672936649662171442790869165146474253874159923393983200916285793997577250314208165727617448812668338206388979748753090246099967269488798235543299690837356088348968 (-83639121694950036617753/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1717561145541922993960396913723879357796142309669516123249227116818986778674140127954080332723199973991760520355394828011457613379192167275546336761157102152870536437674012940923368203639287996513736228121435413599251045456849060435206197697319208 (-417960715448531364976879/108500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2502791083370845881014153791579856263947341674489282895671362978457176772904429928509825333174288867397755348276230809863817010036540655105021170705662833724276703809233759304888506218473996144914296961195756103466700851244030489782789543733326120 (-59636956816415599625603/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1771391713495385507091307822745309120964906807102280101796362604662029244548048779183001168952196678013727522674948706063767495449808761431573146016897096643343893689929058429613013745181019434695293136761574393486452118462030393686072576072450344 (-26182728466523642619029/6781250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1261479637574806209650696159000574132945775461353247567433847260519764895632524168043686464837432020549804738287528641247139723450019424247920030817414393765538763766551058310679660528884383378564901073255704038129471403705940200167799581141942567 (-104569155022770586817749/27125000000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313819699275238494278412507708307555882956150970788673104116070883777055575891806831992307796362391231208774509073624527255178933834129310428333678298211525231542674378644502663630248501057856571507903899224673302050670473368667713864998043144323 (-1674267706717051313093/437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3016674639106421253598191836565228314096173773913107813527588315586301283666766713649314436097272046586365652972222295155786991422985320765359816853992063938339938965934083584201541893166114581584899564906407763377588992627319244302853502312726810 (-2996236991743717448613/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2459455787806216986251542815551767325417518388209813821150023882519668722625186856355896768098453831671218864263769820733264182721708633448171549875950562672594426898993958332867421239633266405909620337785178171333145128756309144986526867666583823 (-368192113484685778081/96875000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2342216830574401293801836672496683026943623061766134966206514926121152901908527602159646829025561697315115209207468268149715755929731180979674360901210364813858319085625554673683156931372721661531931174484660806795942088353357358406090606785151247 (-5161553154903230752213/1356250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2937107306633376227082841694215923530247090085762913132404718547992400340603830159157734480484119631062022126975272845009762161900242589872882767937690314818468753473453103305332031533078154511658197736812964657347488616097624838340327746673393939 (-103608052041408985196999/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2547176356786271834443030284524206893189232545577859217191627567328392681047204112201951719618761966770343326856504706537106792620434373936205357809846256050287480606932935653326125779242157850715747397215968532949862133523170803152392652256002324 (-104890424604960024740719/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2330764281363547923276217697534339616951489002131294187632468093015961541217589776182638523319132722329410406035631370525304149423332894692607081162723636072684068033063045401965257360386886750727948776749804282386587301673296708304982135972118802 (-25984744891935514964689/6781250000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2214439701657772290943785589255426912621326423196766028864832022622986114756413887796985984589526841775727914893358698964531912170094308039251671094543959796126247907792701906698560567163690043063488945690662636907779582761662312401867040356647187 (-1610577974873094184981/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1811192336284235731385821290043440421677170066323578810156974113317900413942808425234344608110542548166639757776530976631890502017733486244620128084703263794277097525825934980391891429593988109127101318002057162715076574517602117020300317489778817 (-208212138609712678634261/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1809858212459031952349395522725609383428667204465490216368629778412032851262607745436400018455645855054312555968959582289821055350962455502920295394401832854248852424854168052279195097692718432307410590793963562045265931717354623709846566838026514 (-6304057042934122105547/1695312500000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2200561453821507690504146622831167598735615948428459813894614156488043928716171397072192411773777775222637309518562244627187214752096613390154934597694160970956055734147371413734500879080450027024209808255117597384205955635380192827161429689057554 (-6555060809197610129173/1695312500000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2573355189825208807283897039018509332208173379274789572181346188948482166856963348530182761425754270827611221455925608998340509482666756117109776043284719930822969190547479188147595916457398026250027256799236999768405920184910689184604517200757011 (-323898945217315143567/84765625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1602382656863730122518749695436558212778857844471019221171305871126371782072593832902142370558053663755545597691288120622510565192275801224577852280406606240448354027415149783884989186350080241482527928925684077639017830344794373924886555531657345 (-14958637993957587053041/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1621712423249776275011151105789182245300291253948789095474345501169170327145605609720556717821867585162038263729534612789163152383310730809496960389632066747425804973460302251383033873973408402072841280374852915319165414565768271325756769482129682 (-204083101029562506385899/54250000000000000000000:ℚ) true))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤515) (j : Fin n) :
    Fin 515 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem supportThrough515 : ∀ j : Fin 3,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP127D40N64 (127/87:ℚ) := by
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
  by_cases h515 : j.val<515
  · let offset : Fin 3 := ⟨j.val-512,by omega⟩
    have atIndex : supportIndex 512 (by decide) offset=j := by
      apply Fin.ext
      change 512+(j.val-512)=j.val
      omega
    have valid := supportThrough515 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 515 41 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353942809121484111329020355322036829953485034527327409044821746506422804884980192437225669196764996029472018171658555530131105273241554796737838696011553568420844915910148594218521244842888602782085157786119363162594889910884336106342224370630785 (-104782823323216420724631/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357316173251237335963348274406707444342538885237971001237457709602701652198196686964152872824418780230053117716815532313972361603146043870416819090655902233555404403086432802545144961808567960975762683365174367150985634524142174951060204366938370 (-20977642941532009871571/5425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344923564240004502571460311611904749428621464335486785104856314457297467979284650801344627405640608843178465036752901834260093958160618722437141230441615703770242066221791442699486295740762748449284723151896268043254156457867790986211053418135809 (-52250523575781805050477/13562500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 515 41 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3353942809121484111329020355322036829953485034527327409044821746506422804884980192437225669196764996029472018171658555530131105273241554796737838696011553569145859776558097665205969246540165746183460305491700141206896258128973983517143389529997441 (-52391412077055387477723/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357317918395639352647133190587583789056282019364478187473826900953765771788467147016181324253487170196810672044238510339207544560318788138440668998376357197263346664171201243609798905676066401616395759883600510423769778737554655644656081027023106 (-26222067161483697553473/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3344923564240004502571460311611904749428621464335486785104856314457297467979284650801344627405640608843178465036752901834260093958160618722437141230441615704517984392368803301818540719749572810528135145171434061546847463293350305756174337620394241 (-52250523064764959812977/13562500000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 515 41 4 :=
  .split 1 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352412994700834985986433799143692140398315522566979386188918630068043080306898557320827657571951440521609866514484345467611130315061797812630951981762320298320566326376024224590951352637151751644517389419094721906056878065694372016972099402154243 (-26183757718408918315839/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3335357516128096862194731757961738599011856113511536335487767230676006141292902868790480979884951974648127563000623047533985194566523790230478476502544322789399875506303498682997951837921427721813634538607883459351416800934897772515352156174463104 (-104202189464568504279063/27125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3352563832480447283313583853478777119517259677783785115426613354249850102978654809942720775796005268645578956678716367170357268127830183041062638121169006228709611970357095978835839167257716952988643735513797505823067169678668298104485392062693635 (-52369871952269995513041/13562500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3336204275820278576171562176789507671014778745061894034244333541318230952344577294163610870647932544704823233549175344694509552270478154539628991670859432456128637828560819317553090389787803107699881891821692363161485209786694761273728780122538243 (-3257145095413621626939/847656250000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.check model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 515 41 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 3319536219304863783779615605961468212783638935154059212844208108344393985736168504732567605337511916623304881092235884318256504340735979108141871705375686671476549363738565426702965184465695529471208392004330658302125001478121727530413475768000772 (-4148316190592387421969/1085000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 515 41 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 515 41 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3353624880277079197080558889566632021167377051446164857455089994592133198374175888423047951314935526363029672831755379146966455461806895531161660082872472623069026768032247625497318638491137719790491307301190491673666660148893063261565894740144258 (-104772893651088572052621/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3348129446600994026933919212798648277325985115499012885536591879321004619915565725998634883875732962434240946267686142469701797864894352062154860392449596703006046253460319003935100781904612465374923733797222969506304755845543631937014800309481602 (-1307515048356910792647/339062500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298080398191984176167897434201567911226263420655376626136049698252104614874993522311815514463040266398397684388312938936106516064547468912916674870913503063005588420942723431014645867930771752002393068761892601820353983527883621186445808903733510 (-103037589223570710963249/27125000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 3356101656934923750432641571628588044225044796093263482940877314953066557283597150995091069827183639528913504202539743737215307895464282184156674498536075327623299311142339873256496181944758247996027791219616526515819062391032288944915324380463367 (-104850270023922870863901/27125000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 515 41 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 3287915192517578710480339863316051878834463447072175352667591376740443968970207208142494359918157719285311007836337762023889057144269035653671175436671294160779338145281029831236886052421558091573274273661438481682917416602264111750510947713441922 (-102720010099853581806009/27125000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 3356117832079309197756614474741822826175856040252693279448323589540717372383153603772909159469449638946615399732130408410375617370085051849028198024431201005007748954515838721791655272138948507260294659588829128822057696837141256299608671173034249 (-104850774682786832515503/27125000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 515 41 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3357749984893344721781163587404018745164335283656631632054789797574182370947419210902075576567854237606030128612871118983969950640580913279097006786061380476486136387858044604791581193737695756910137779103520619233237518540835078183731857826595079 (-209803543620653118237/54250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3324502639804652686085150153633457114722357176854004454334385040579875205926489616430339881513549762167767298368887299917743363755732597675103932375799279084153085321471647044146539565291063211006537736511069767470002285443848114538079373131858183 (-12982883099788518855801/3390625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3298241941260393382573744907717501301769397803174810635563478439187754584264146899881595857284152643245727703258441516142725115093870845246931624399809606674050688593262115532439807050171639403568445837155930374760075746365808465995866513379078274 (-51521318514638200558023/13562500000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 515 41 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3296976685521754316937919184190695624689878641057698990814135725495757636781813018966245331332892559228808695770587170055712734375505341851510038995272794784563610418722006068882291854520390296338590557326774086394936193171389133537346878229434497 (-103003106550639859826103/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3357542495037984071906982786996632461961063028547329913566620894818212359608599339732568617371913367287727047149647591890657498063481351989999417926392431693706512441507741112012128347281464306996505826679265955659846831836364160171064884804915329 (-26223821288451256517079/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2797332648560662427504654771070780161596207016126904797945051048745595609520262199965928645738501626185118039171812896583499582153998315602665551265350965624504602347237453679227125778356394455073779297244462240774567808398899977516445990108475522 (-26149626304423830027587/6781250000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 515 41 4 :=
  .split 1 false packedTree14 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3254953608313039065494143061463535992205562594973908713906782197571616208969691971188944433607553452432847590717050328358770609673060132797792439942029769323319053497037803063482366879443382958879533255647652914100186157718103731541485026590146825 (-20338047235809802956141/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3355801544191580850614955689044128712277468878409399979656689861966280291955843924703195755753637260493850078229193533953470945257177725449828088338076710886542513876246207912538822536421104756893848533341810810851947426573964226996344536987554057 (-419363579129128620035463/108500000000000000000000:ℚ) true))

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 515 41 4 :=
  .split 2 true packedTree18 packedTree19

private theorem packedTree20OK : packedTree20.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 3343479235848138445767205018857547200544162298394797962983466092492136648544607663815893634529264684620339924239437873735522143014395259586444628943074593511605641346452317014056563663534764840250036664260563872229817604911878096084544272107651337 (-52227962173410408759501/13562500000000000000000:ℚ) true)

private theorem packedTree21OK : packedTree21.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 515 41 4 :=
  .split 1 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 515 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3352646765909955979416763478158397152692214832565147154057442900281979972119394905433857295505677675153457367737198328526454426086888003818207612662659177453659557480304835338032902205994114464877388229002905789582967255260905437773592029018013962 (-104742332555763903893139/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3318118875533906101941542393713718576522811689935695465701940119568344309418795935212931285797807420728199372094524037104273978197371663870763676758785827019461093188311396008654599053336300531534559843119747443121360881829301428866712004079206671 (-103663624015761577433619/27125000000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 515 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3309171207619853749374777205145157986537719854633907216137634321142666593675731219074907825676125688844063745354664903017839091450599476235165783080642376983738768935351474872510147501109676345419815766430842473081772321283867072627794279691272466 (-103384085890906173019977/27125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3306790960889698504754204588310834577684634983894500127275754940270688173659922674558962349115885306922839909542624744824261858645660405156004567816912278331980534780347562544318224748617097782667922500466443282793420239025075437513891168681689363 (-206619442981142956507051/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758509827575759476934066286324609104759309140368220062020943902663329228499586552617745011762465408121867293099789505005756414783481907444886234078419688339669661055286625625395357191049476484443974999208525545403100303263088023991535452646027540 (-208952718953963119188689/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2482702048935118622367494309832503292492260632545222210833554003310805617287016696140530106657517416934237169132536623329740330113841225325899672434137799828858971426691353144603057197214333934869555579825912257485504508929766198937098400440676626 (-29633516099407593534953/7750000000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 515 41 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3295265063520083016555259203880174548609772946428634725731076912869109922280454643870418040864530805384887110380005478873385535324901159321383950752366831522610004315043359786418220407082569448805975781738438179334303072714268890778641498046628111 (-25737408462961096473009/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3326038288737931292272659413695594339870071822494509727560328617449675799319286238538259795978205867558808112218234927127525143343778811785445973891251783768632724736132555176406852777279817780898611259625638546620455758521154691599785599482941714 (-207888548303815798627149/54250000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 515 41 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3342325408881936585274562891718717353260839321057161360043456563875904070212749630238925102727433317307012509423138645499096486039039542362255699195692960381800872110457534329731619208315912872272398383650698065238582951943671464460516889679184139 (-20883976113575839152699/5425000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3303069922319906425840691630507984113767556892858800350006937452056013245728178756735896345698147910195214362510204480862861736213975202097377804154729426442448607850649600450440227878619821929859548425934756522719282421281554721835848186192019734 (-103364390216651380044791/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3023365366463463463272554037571805621150787998756691484970870066320211034810793194219806721947738131615798392342769197956350274165712042100863875175241571000676541620940732923950771581682839807907720752731226479875134814042084432058986548414464280 (-20803365097466958153573/5425000000000000000000:ℚ) true)))

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3342349476246530309921810801224220438639979840844130784549745939078081294066154551923638013586536895617378161380342411205870556110610205095901253887260806094959108296986578942622500481083452158750946849213965478719767950785196763612839332129112332 (-104420626968278074070031/27125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3196099160329166437915442330054757242290456207417134157864294346719565505021871807616637828812025942714961230898439621859739720102653192739016732354772429515748624036210515285145993547480370070413853950771511782338934672864072718355857819582304540 (-207836851190219275100501/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2392969745210050136628164026602676060281946687821427109047749624946289530076696828274324164925712382999026719812113603166183781921901737399620477663120610839020238395282661653032953953663708157730416916681943020753169406663648763575215330251063581 (-14922751795333097973287/3875000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree28 packedTree29

private theorem packedTree30OK : packedTree30.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3125078346980013954579308815360917575443018037789885058510789397003017038138694982905870413274023315413770953269445109718348061443765966206655422322506312478323998766480184742358898537611379803310856446350831468230690459374902915238494236103680131 (-52305524587735101128023/13562500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2575735202132982590739790199245294687562448939586633946890282474422381157775606225269877657089196628919702764221466142497838192042565072307681165183271009865764942730833620643099509763944808686143332996505841014061140629491664950401726185628004483 (-25889945430591163831851/6781250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1620664216590313698598876535584900718995331936377103189258793309266323862374351952738226109827477409515230717096353134897511361071906348830530587047335520702759731976319148982739794307184658259569732586743514393683902523659429343706353718571163779 (-103489854767391526880913/27125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2874374757083499558008777151482807072382223587747492673656455360722461159800104399826372724329815007789185036231996438144061045250073027118649268127512578019819934441873133755372704910394497139343028531519134498007807006254821085088219056650997891 (-1487150948888598714917/387500000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 515 41 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3133379530057253528225900535025118568433939258812461202222723146708980100294886175570242077272052371850513459195401210043089189261165442673286279042385502537571410605258435121462799802644199899739648804122485803828766245342121981871429775536087324 (-1297452910083310191123/339062500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2008782925139832623937420841124713679246861463354297857865668168456421188063886926620300499323937481902883270131921134689230246360597426728785825928769362653041133820536625096942098558305086928154594494624439244552724296118664782795406025781342497 (-208812591576887379610233/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2295548517576724696483248332893998464488410075574574055905212660931348278976873706138296115395513717197666341472810249232109929445638332723965322879169769729657643137641713557646549899967167320241492993230184641932251047669277333827146452864774429 (-416011956176048761003729/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1435869886041521253250960848692456682204456686709365169562613436997092851901009966705434572168541665446212765640500098219591764118901870575322140572051346968325977237336870089399808658614960086627334822557236309582091736866899282830485747940725026 (-415409127170710190133599/108500000000000000000000:ℚ) true)))

private theorem packedTree32OK : packedTree32.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2882132575125252981773820913941081867488962843724751943437287740293393145763429780191278824435478837422392185751234722718520230489765984841046433307800227192455864548163530174651124255729880762605744028539212003794436627738593723078538022454227075 (-14881886659241430325201/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2344033812413498796633090016320245848057293896421414581879410428575590443116358469935567899591625874782367345926168691878221749197607655717235890382839895278468571741219279776799577066869607317018727001848950210461220175839530699029368994867490947 (-1866457621912816539231/484375000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 515 41 4 :=
  .split 1 true packedTree32 packedTree33

private theorem packedTree34OK : packedTree34.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree33OK⟩

private def packedTree35 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree31 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree30 packedTree35

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3302698493078449407160907252655237505126762057414240926854473306217508123197539523564559671965355834158841615939116566020460413832524874243313628994282837239114764659010359890704003864898691374945015112978662656048304935640460978416070563999551766 (-41272746526437388219773/10850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3102368418215126425959213428694701860601864938736795331812171178795405983045732414924008224432023528003637962694343677622641045785462905706089992641344283699754086428965697272243091748516907231818365807691256939132889667518545641467511805800317208 (-52033752688493708447111/13562500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2752886920217507683143407573771520389723613977431015995162130749516164327824863349268478621564935587110011830142080955431007791164635721303471940624651000160265888368011174589731876698426564649845445148212686267211308631843245606301745611863871619 (-51319493020127225081681/13562500000000000000000:ℚ) true))

private theorem packedTree37OK : packedTree37.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313663808390938352124503580414994074910500911814361394161596993876302064858143241139558939169856383639066307421000167490089016650594856306408305343424525158393462798474232377753942520863564449408512036913912927906027155497454492260685407019323674 (-5928318627166964794277/1550000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3223109203042252712300904932094137538225319212692313282214215839150641616476702464256765625309584679335456590354413391715560439501710689950043351148220695705511052420400180065763696496694908781880040400490498095085130870803909458158681347143368988 (-6458734229394983838047/1695312500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2832441281318726761028398338650364364610176688298274333930018729780083023263414321882151723522164061900511551402786741055143440990354747195229816910801439192280968432402769109134720123497128404820185169590385704035450403128675832910411173271277858 (-207291769956415764597639/54250000000000000000000:ℚ) true)))

private theorem packedTree38OK : packedTree38.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree39 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree37 packedTree38

private theorem packedTree39OK : packedTree39.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3324417804949153547733020044180087582233686551228100822272304530580788961692789296593988101657043688977660856514044932425880545741839271662935929901771190703759474601183019871851542338724297879853595394641091206724655913368140836028518363380301955 (-10386041379997916785239/2712500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2527256966014611673729010444496875617643358112862396128989336546980477093864707011699314346158161726210106660736821760499366076327304321949545985553122291519056585303980421519292603176365968311016772480026773657218736314849204625378995952854331680 (-41885183895868461680599/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2673712818267482865676272214264710228646642874188632141975396462686844989527727157142954624007798118491422225974644583922136420935167669696413775508209843972265089647997211736964266266920193482471144014037751605882110455282081445611507399684993155 (-12875465300450413467137/3390625000000000000000:ℚ) true))

private theorem packedTree40OK : packedTree40.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3350666573998841531737991826359191720531239727011578169701555972212385302964557018005960941291392717691996740789603403610552170894857818420346562057214751344034953432807200133457043123530737335095410252727059982751408573669302966757927691895415066 (-209360940716896308661311/54250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2910397038053524730652433237081024321982225704645739686883267476030094480420832731649263584619044438735512375162117882917099617801393671881112951747129695136514628328206544964388305119602342440046025045254627194354059175597061012448672648255160609 (-208265191605888205237731/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1854156515170585309832165960853309274230183622952208082335829144505216030623946331675021314647188590247937257088200607553106221194686853709298547316504905367502632673479436256909372681609569495597024482918737034199949585959563798482131377426006306 (-207798450901898205966951/54250000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree40 packedTree41

private theorem packedTree42OK : packedTree42.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree41OK⟩

private def packedTree43 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree39 packedTree42

private theorem packedTree43OK : packedTree43.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 515 41 4 :=
  .split 2 true packedTree36 packedTree43

private theorem packedTree44OK : packedTree44.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 3172249938785785659765228497617084510933680483504841381104833001959334203933830619217321183547874863235273816819093010554924310920466778526494020866565105307880097910088281716925959862097448503610000238173714985664507652046109688523869035718095123 (-26205531054472270344787/6781250000000000000000:ℚ) true)

private theorem packedTree45OK : packedTree45.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 515 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3310325008539124480736113952934953009300605506263175063467822781959575997627453063964126707633354023622713559736321935019300214581242888524343671559476651141723748382122760416340271883671387628879365040380817228745624631995230277189316514602635555 (-103420131423322330441911/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1916865596435289929201745665575861656822972894788108575470328361441034138103657940935865701432937648464702143753009061116139547645417309941666314501319225364396662883283975492856854173291280406498301759531895810721775795520482338252609939899879715 (-415600514760437214288657/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2071964497739741849411793856789383675927794431017555390087740418127829598535433580320575496586395309076452163735352812599380330238809277410418993330960637983515988227116510942477177124377537158676329003903489428158850563858613426690628174585008258 (-208137159433773964058489/54250000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3144138736001744741678279102391250375769604699476537318242184726005791151332826580178024360950322815291360774277604388723396280140828053944159865197421007497191540466849951174638578678909254586930411365313931534537754777258497109870075697287262337 (-20899540635843724611749/5425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1267848685329324435458155545882515879324831860998025339893009890472453947135144115692901130307075748532567524705804703580124968751422093422134135027867373657702696862695638002791648998192199379198917133365331478848753452781056106619614094974447892 (-209304881379307525010807/54250000000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 515 41 4 :=
  .split 1 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 515 41 4 :=
  .split 0 false packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 515 41 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2625080879207048341210037165014930282778312223101996153300303656293249474305599216299021730518144622307280418932733413947899214051637813696655498167655902965377796962626117403347747161376901445516665341255792085662100571294748759895423799118778662 (-418175807313116714640301/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2069481834475406454667595882446111680137746815941964130933651111687248050488137068437063291793536072829619888506726548032415381999379001071911800624670054795340094729897542862021531747241333718549538813691644506325250190793797103059406045509685539 (-209774582130204808447613/54250000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1869664259033884536603273408204589091941847275768832141793494753540630021566816973262847008596121023343065052251132287822403132145068290095983275626565349682353877925663219056308174519945950436515037805993949254806135913287321329803365230953660710 (-209559467334001658038143/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1119536885028014212964950767911874746335408067350916611453567055963443694126951066192091378867041952854417494071897140598126087365904321061328781593181450020661182122903530703161471859859949121897748967746527817645296586799268782371235591290323235 (-10436755283926625681033/2712500000000000000000:ℚ) true)))

private theorem packedTree50OK : packedTree50.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 883134050241653706765557051856504833669854403545156495318463589835834899288108964176634559642577667068164963557235772472388346636094805299932570793058932238137858106833114519008926014991844962336061177540550884499909346201610577450081998583525506 (-13041715590059605599083/3390625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1090436029086249964719785014375197899887743812829301731575942974022415661217130248286992682626970627808203414567249432596260708188221416436255038107226972204041145073955552812808125701487344144711532538201928623202347215670836259557715266145829159 (-209615194898333235334139/54250000000000000000000:ℚ) true))

private theorem packedTree51OK : packedTree51.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree49 packedTree52

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 515 41 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3353220736089811260022462618626718215715313681069929824419221361587396153762209357666218801591128509782614025859926323625823448518337617392416764100667435697725567137252073083724773806145665498584449476223291305555521233209113687969250431604678786 (-104760266723186778533539/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2767473696681128580525098329014039770547689411796660380761080006296575567391197520946989245635463725121072793393877816829676350710299544146885368852892967582381127733811991452665420049614506781810685802663187527888574359490350538622840707784839298 (-41054312947098749481153/10850000000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 515 41 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269385848332792247677869607641807637378153209581200453494381422576226028818013589606661501311671606037059765243279380903418841860622410473526006127609878646768437744407021158974500203333919295063312597249435908655792980280982884773900526927716648 (-206602474988672444739931/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2864440900253597394171717931519243377502203831932171401211697830844169159272030080792755288577923944673064610195464003731546608972216624367224033019883192563378690464897854299380200979621664108453712862990047765501065316923068189610393794438557992 (-26044165239877140016163/6781250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2674174239656852106594643724049190880541606811209711312624989958108843704470542592492743462563115522085095237968099717767650141809917790403491160972688467466069690963438686131234396973455347501431193275243962145544753651902463550064832802130764071 (-416501545119930088985563/108500000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 515 41 4 :=
  .split 1 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2351858492928100222326999239155117345172923765003385325528047091926647624149493587594672936649662171442790869165146474253874159923393983200916285793997577250314208165727617448812668338206388979748753090246099967269488798235543299690837356088348968 (-83639121694950036617753/21700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1717561145541922993960396913723879357796142309669516123249227116818986778674140127954080332723199973991760520355394828011457613379192167275546336761157102152870536437674012940923368203639287996513736228121435413599251045456849060435206197697319208 (-417960715448531364976879/108500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2502791083370845881014153791579856263947341674489282895671362978457176772904429928509825333174288867397755348276230809863817010036540655105021170705662833724276703809233759304888506218473996144914296961195756103466700851244030489782789543733326120 (-59636956816415599625603/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1771391713495385507091307822745309120964906807102280101796362604662029244548048779183001168952196678013727522674948706063767495449808761431573146016897096643343893689929058429613013745181019434695293136761574393486452118462030393686072576072450344 (-26182728466523642619029/6781250000000000000000:ℚ) true)))

private theorem packedTree57OK : packedTree57.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree58 : ClippedChartTree 515 41 4 :=
  .leaf (decodeClippedLeaf 16 1261479637574806209650696159000574132945775461353247567433847260519764895632524168043686464837432020549804738287528641247139723450019424247920030817414393765538763766551058310679660528884383378564901073255704038129471403705940200167799581141942567 (-104569155022770586817749/27125000000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree57 packedTree58

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree58OK⟩

private def packedTree60 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree56 packedTree59

private theorem packedTree60OK : packedTree60.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree56OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 515 41 4 :=
  .split 2 true packedTree53 packedTree60

private theorem packedTree61OK : packedTree61.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree44 packedTree61

private theorem packedTree62OK : packedTree62.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 515 41 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3313819699275238494278412507708307555882956150970788673104116070883777055575891806831992307796362391231208774509073624527255178933834129310428333678298211525231542674378644502663630248501057856571507903899224673302050670473368667713864998043144323 (-1674267706717051313093/437500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3016674639106421253598191836565228314096173773913107813527588315586301283666766713649314436097272046586365652972222295155786991422985320765359816853992063938339938965934083584201541893166114581584899564906407763377588992627319244302853502312726810 (-2996236991743717448613/775000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2459455787806216986251542815551767325417518388209813821150023882519668722625186856355896768098453831671218864263769820733264182721708633448171549875950562672594426898993958332867421239633266405909620337785178171333145128756309144986526867666583823 (-368192113484685778081/96875000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2342216830574401293801836672496683026943623061766134966206514926121152901908527602159646829025561697315115209207468268149715755929731180979674360901210364813858319085625554673683156931372721661531931174484660806795942088353357358406090606785151247 (-5161553154903230752213/1356250000000000000000:ℚ) true))

private theorem packedTree63OK : packedTree63.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree64 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2937107306633376227082841694215923530247090085762913132404718547992400340603830159157734480484119631062022126975272845009762161900242589872882767937690314818468753473453103305332031533078154511658197736812964657347488616097624838340327746673393939 (-103608052041408985196999/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2547176356786271834443030284524206893189232545577859217191627567328392681047204112201951719618761966770343326856504706537106792620434373936205357809846256050287480606932935653326125779242157850715747397215968532949862133523170803152392652256002324 (-104890424604960024740719/27125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2330764281363547923276217697534339616951489002131294187632468093015961541217589776182638523319132722329410406035631370525304149423332894692607081162723636072684068033063045401965257360386886750727948776749804282386587301673296708304982135972118802 (-25984744891935514964689/6781250000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 515 41 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2214439701657772290943785589255426912621326423196766028864832022622986114756413887796985984589526841775727914893358698964531912170094308039251671094543959796126247907792701906698560567163690043063488945690662636907779582761662312401867040356647187 (-1610577974873094184981/423828125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1811192336284235731385821290043440421677170066323578810156974113317900413942808425234344608110542548166639757776530976631890502017733486244620128084703263794277097525825934980391891429593988109127101318002057162715076574517602117020300317489778817 (-208212138609712678634261/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1809858212459031952349395522725609383428667204465490216368629778412032851262607745436400018455645855054312555968959582289821055350962455502920295394401832854248852424854168052279195097692718432307410590793963562045265931717354623709846566838026514 (-6304057042934122105547/1695312500000000000000:ℚ) true))

private theorem packedTree65OK : packedTree65.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 515 41 4 :=
  .split 2 false packedTree64 packedTree65

private theorem packedTree66OK : packedTree66.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 515 41 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2200561453821507690504146622831167598735615948428459813894614156488043928716171397072192411773777775222637309518562244627187214752096613390154934597694160970956055734147371413734500879080450027024209808255117597384205955635380192827161429689057554 (-6555060809197610129173/1695312500000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2573355189825208807283897039018509332208173379274789572181346188948482166856963348530182761425754270827611221455925608998340509482666756117109776043284719930822969190547479188147595916457398026250027256799236999768405920184910689184604517200757011 (-323898945217315143567/84765625000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1602382656863730122518749695436558212778857844471019221171305871126371782072593832902142370558053663755545597691288120622510565192275801224577852280406606240448354027415149783884989186350080241482527928925684077639017830344794373924886555531657345 (-14958637993957587053041/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1621712423249776275011151105789182245300291253948789095474345501169170327145605609720556717821867585162038263729534612789163152383310730809496960389632066747425804973460302251383033873973408402072841280374852915319165414565768271325756769482129682 (-204083101029562506385899/54250000000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 515 41 4 :=
  .split 2 true packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 515 41 4 :=
  .split 0 true packedTree63 packedTree68

private theorem packedTree69OK : packedTree69.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree68OK⟩

private def packedTree70 : ClippedChartTree 515 41 4 :=
  .split 1 true packedTree62 packedTree69

private theorem packedTree70OK : packedTree70.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree62OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 515 41 4 :=
  .split 1 false packedTree27 packedTree70

private theorem packedTree71OK : packedTree71.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 515 41 4 :=
  .split 0 false packedTree22 packedTree71

private theorem packedTree72OK : packedTree72.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree71OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree72 from rfl]
  exact packedTree72OK

private theorem numeric310Signed323TailsG1S2Grouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (127/40:ℚ) (127/87:ℚ) supportGrid310SharedP127D40N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP127D40N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed323TailsG1S2Grouped4Support16 (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 1 1≤signedPair X model.core.signs 1 0) : False := by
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
  apply numeric310Signed323TailsG1S2Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  · change rowOk (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=tail310Escape (1/4:ℚ) model.core.orders model.core.signs 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact tail310Escape.sound (1/4:ℚ) model.core.orders model.core.signs 1 (by simpa [model,signedPair,signValue,Rat.cast_div,Rat.cast_ofNat] using hEscape)


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution :
  (∀ (p K : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(127/40 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((74512619/65100000:ℚ):ℝ) ((256391473/108500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 1≤signedPair X ![![true,true,true],![true,true,true],![true,false,true]] 1 0),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed323TailsG1S2Grouped4Support16

#print axioms solution
