-- Prove2me | solution 1 for Hlawka310.collision_cases_60
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:56:56.19862+00:00
-- url     : https://prove2.me/submissions/6347423e-081c-4858-b00d-3952cf4bebc4

import Definitions.hex_f6.hex_24.Def_Hlawka310RealMissionGeometry
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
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

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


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





private theorem rawFrame_weaken_k {p k k' A : ℝ} {X : Fin 3 → Fin 3 → ℝ}
    (hp : 1 ≤ p) (hX : RawFrame p k A X) (hk : k' ≤ k) : RawFrame p k' A X := by
  have f := raw_linear_data hp X hX
  have hs : (∑ i, lpNorm p (pair X i)) ≤ 6 := by
    rw [Fin.sum_univ_three]
    have hh := f.sum
    linarith only [f.Ptriangle 0,f.Ptriangle 1,f.Ptriangle 2,hh]
  refine ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap,?_⟩
  have hh := mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hs)
  linarith only [hh,hX.linear_failure]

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000











private theorem rawFrame_weaken_cap {p k A B : ℝ} {X : Matrix3} (hX : RawFrame p k A X)
    (h : A≤B) : RawFrame p k B X :=
  ⟨hX.sum,hX.row_total,hX.total_one,hX.total_cap.trans h,hX.linear_failure⟩



end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false




private theorem frame310_order {a p : ℝ} (aPositive : 0<a) (h : a≤p) :
    frame310K a≤frame310K p ∧ frame310Q p≤frame310Q a := by
  have inv := one_div_le_one_div_of_le aPositive h
  unfold frame310K frame310Q affineFrameK affineScalarQ
  constructor <;> linarith only [inv]

/-- A left-endpoint replay frame keeps the same ordered chart and its true physical deficit. -/
private theorem orderedChart_at_frame310_left {a p d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p (frame310K a) (3*frame310Q a) d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have compared := frame310_order (by linarith only [ha]) hap
  refine ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp chart.raw compared.1) ?_,
    chart.permutation,chart.main,chart.ordered⟩
  linarith only [compared.2]

private theorem orderedChart_at_frame310_of_constants {a p k A d : ℝ} {X : Matrix3}
    {o : Fin 3 → Fin 3 → Fin 3} {s : Fin 3 → Fin 3 → Bool}
    (ha : 31/10≤a) (hap : a≤p) (hk : k≤frame310K a) (hA : 3*frame310Q a≤A)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) d X o s) :
    OrderedChart p k A d X o s := by
  have hp : 1≤p := by linarith only [ha,hap]
  have localChart := orderedChart_at_frame310_left ha hap chart
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k hp localChart.raw hk) hA,
    localChart.permutation,localChart.main,localChart.ordered⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def supportWords : Array ℕ := #[614037560963537090681295641432304666277482270853489477728563281202298544648750740261288648835562027243184610997556587277404035584376376158694524789694811631177029067113743558403203718274021742472864459161518826196548985323681487487794479106036078688404352200398655545039161675840229295908581180764336779422629149284554184693354905873460317027383805175752639203223136904783831827170080754180124502828518823016214698,
  67546802002429910918774264362171099252742735434775929871178174586826476871560050822230337008633444893744937807388741433705148655019657525368517300291158832800343185636735508395116349854440551159306893122226563385682784863491811475184996963307854961565769900389136905681721202871022030020378846767424040495403178225140672166106265588685682496999565886525147601150378576426872183661709310253382077455319766637640878,
  604222205876891894772777075616239974339703066827893001239228960027432855015173713052267907886186957469823532238001621473213159983520041378564997775473356398689501528886212070222905371993894469302183044551251423517677577323852059152202976442852081178577241149879499455488068221058820815675459238846369189845336896300388149374187358753081650074010744831832995544995167051378822177238779017712630951836082468540152290,
  605372508266827188055062892715720865809698781180836729227864077002660272165557497495486857801159468166096457596866366429628612705453385275741634873598990084475335943328380566812884789996839011746427980468918792578586923555611856424809859627099433948980669149278699096878974125890062887212367230084083510726463014514961928644863280758435335542130648402010098589105670117190237962727241054383783580860742350398788067,
  581446297194738129012261673385385390495162297344942517508675836840395400600946165169787928254242466746687225118387315908948293998175486586136792485076258180583294308970742380602105205690821713620677358067277396114463723629652714456053351364677174191454835345532059720975809968878054877832098885050761271757068322523714980213770185526201779461060094446506796433147560616669633182179502801232801368949940669864620028,
  50229819277257598848009732773031800761811704532282197202894327054534278686508136700848189998098124768848883587414283514973311934506566580482491262709282517153016511085204337326255055528333485649622154379465481616596320378823093265343019316776850360518080803989408768907673616035795214046210584715519962338794727861699795606992911636670336864209408541043445603109051489866587547518880476061730273164964664879048211,
  98580948678789518763650757887792303882988306092930993633887815123690905058470536248977764122471292750833766972177747251811095606017093160139175393888447067212725557199627385553574391149924928871268719225857664861068767004467100667135216079641992484571206710724717618205510854272333422140481120066969279767631802063474704401636672312434923608315353534911313796780059379992905397930275064417270841007896853014748577,
  603325069817075787072547516636819371160898366860007987783337148745021107822176729732445654896690384209609604110240502421210886172954246914461383117613331419419172724858679092727189459194827361721157520738179479224524577668335515480987678566727905492851579297092931014977772784443236952870684536318840236138224105060031024683283466930132362775448616029543829293622654975925691786464945415406954517948493286917722265,
  133575669290054019989021197190593312269088383488855995636417271980327673759286863332366822960861542219765175035454760702062077472899628734172263491598272909409258545715807908823189455316602790739320790951936138116311596512398600556848626444676275083731122691040704370496746362921372731801836139055800342039690233755999818518213611898435617130551095099914427161615052639211991020356559799490467632519555527204393447,
  151191681081834051571344998636781176807387997659663328948031164683527477123759628589372143329757607198252263732174851279402418435638777775285566351659785934349811106274362484738009448584740376440417568770876237582551758573945540202440493692107757857587973794847052848155266767810090320049688240679351236604403094893203351010583660768003963399643492296380967720025429284405646045992687928595942528154153584460233622,
  33249041413610931941366503001801896164970159661073580190898187532378622908184403970944375262921718460449349255209658170173446115958166654641990294528596783619697913380191183203670988112149941856068715545947577753074669212466685336898554585454284391725479567968539349261240454045302460578692047001783329894397076716458529609064751196763144532862355758133563461156288018626646261936084791572027752947163007118162440,
  632491490032319143149911078033343371386048828402089838670249351223904278726981457712103301945632412380432831421315261248600439954797679772186814372077906974908838590428768885325238438238493940979584483596487550557978241683505770812561094025095277306463972689336355450390447761524655981294888121678829588839530224871916510392261115891789656377771909300387659723795953283187137856549006595087250458929670720721483440,
  657575492859355742373146058030788553004710336933637898047057249244246471847669323637036388249894002342522039556159179956496645407571730952167463997525438345864913876455316437996056515908886997622447705142902682751301781511730491319488797697947101244478806910704129522504577423228929837689050222304268850636761550152222525597267097772214374482180096503935630010423331010820894913693843131370883103773486316980672655,
  688615733749019377509929266201229606415900334825231910576118287597049131526495621938817583614133437609657011243854432499834015787403652884113729296213513915533100363815306457294587377511902217911818126148466272753534310412831278741973831687038022541933364945921817103802794460316032286545267984916726404921090283215345189729799747228454324486887863246093867099435603089353942904314707843108499961579698326407226738,
  198873976534422736298804071390911120646208471406564831304781255856716468974419857324595730049769154993152960716709573022129932951844590316085739558981298192444861038702953608737895063908698132120372057809054125361009535132853150561469640892749568772805478072098245564182135620977896110104274802654408135141508287905455346031656699287590342001006406599608260149849939872115806891334343739769249032542222169007310514,
  617068087193179672379059459675202277442758180323503361015362290317588375934508788195585690002710964616012952382054261455365399277401915215678781044516849269441856903541014543084552130733272301484473739264572010491297479306475616912952860968071438593639103548416544430606424437714530447325044700033629348433638173859165298778298504519166527940544214294814372172706000162966308331772183618317324493995890733754316780,
  621216752790791413939179956269235538353427802264780506043977394978425339548876232491104623687487374325624020595388442224209930284548175170603917476235644247079424196517448869051883579813921285792489645151267042572779711441939349962124725189565121315093186442720388293782489703979478333698022720820635698671024150045751997525718886603698948351413383594160887378991268404931470859306493148601153438650974654537017161,
  620114826816441454505001282276619387263345828897165757193730101653611158522389565224011544449094127145165174541173393677051833997059271776420330358044613015080923877499773820605155828404542690397464510173886951606265297723582840240021339788955837988604585501712053687052817238090830754991484132769683386167813904183626305492696864758906032362186133920304339495411994033215717968728522882824008670109385832723830435,
  605601818544728725617622228708557010581381459914794326171006248374317366274838192691725636551600857641583331295646670079441794838331848803197815349329050804505785862676755754980710250317499225892659945612263645255221734010740705521892282600595734592272902919033285361398110237192006165614230746573776954864104233410285613345176137175551038098209854014417918203902443123621679401641357890201877627892952658532640584,
  61511566589700151880862566532363818006781993568531332751547939367584796145690029903105294705098412858722524457419530916621583059902569500376603617653304902917898640572062791532992744920774731588592442543915826355278487991470190734784175883888362742293882559539600306810908294378310161570828253745129283008876059399826208293725085565668144702530941478578464437198660912994724043000670236965487508288314065339223024,
  217281716342095820103146754671157993281686307642082758405263266800750679718324166190400858022157018242127409642869430205917224923059467905419452797927742841247718979287543125080550602131117473173801788401106167480721131316523748941421871394543427296756089153982669259750534404591260238567730327351431768270466554186779722743759414748143318837096549173812169191502560140798604410557398442630632313262270159875374139,
  53054031487950034777215761477847644269351977916829248710854421662542609694142227764987454228073399250580646323689659498634623418308058248970858006278848751575804800114507418189614534190903043370962942072729976626635006825584582879731514588509132661475352184033993158235456487915062934706468179986925912652302821308046751678931500775973623825802518589777051406927163169454643376482958181964012829508057973088436963,
  614003230581769483398324294176689416517058774845565574537363420060123117032005536514939053376635699900602896050626996797280382726792867039526667196602416405271955426332892943509246650602693016642594529209409386138832313606665293124728992490678036938214413910948423753238556689150820712947252051460418769955218206791671379728783310861764403726690223616210760274663551600817195294788063101331662810728867209996935935,
  643878000949794546562223136757926393977927532957649294750640613493926246879615111074935420687501311072702693098443403813912317064436429315097595402593853962045938071380624105281041178770522310210423396309380391010171692634552895268511864190904240981349323458926496501405620709106669061095927160595198003922697774190667941842974687452313878822528880108579788469578724666756093830259934490130023878958133065988049481,
  135092938106313443029802696499320638579954288726472169544380784984220191621996145059600516422225432950957526841100031735411532290550849204452340066993663356089017595104751931531339236634279897916340187603484800799519773893431454041270777310878696964186130916845830489931340626161310230451170346629454924259459268228596863225890940557865596081243717347899918249106614191924321795365404632654167456472127473201039867,
  619755128293166093430342450832984183932444895168211769774447603178689754833826947442977397882234340784425174453793796734443002615818579553640277680121206717226981216188033043130392568801984819170705113565124098944580263161748219590916202503561788765570968802371410746699854820366624539077165873851017744835091623847687173434432670477466763671593464516315434426156372811816544142003649553661967244277215685718597385,
  644941221414761806188109103021022598415596061654599897528088177152840235770522804375160924989363325703636363092237816259964778218917892837137594825218438725285993013219519929268534451952368491080968443146860109124372530799616990159515786213887016532314191919164768684668809139332368600113780963146268725838045191222833487653309664781093485050615975850103914265462379679021973486848001756860874744723134536545889953,
  614162138506533623580142791449229252655699767019741086244517350765620250038064466942329113890358347309656962616883996303038395330559166596372827550903816129662194489866390844701089888409621010489573279622852237037161418763925083385295888418898344732040957747658607261423580119483247432722700490474436504032911849450731723761299915912973328777676263387211805989652953187642687704964138073142927673277961420790855479,
  38619718660297842038568328298995365863803595245467156842379478264309858044744811986824888657525041595131159726553778767716273882764683827648862523020164957440016104498722486650220270583697934833036271105555764657515455159633122377438046698424001181758004929920511240130667305181946526878044592865697238074540076903353171037343239826412097387645599078653590556983510874040633516524210698338218646379054745245611303,
  300197159540695618748651928948599690165812475329689152152635221223350541597289774341940455000415190417467271696652621915222516495924862255914706650431532402455103231804585205560108028873800313561058849333297118715620910953099262978718827080302788233485328542643520072945875896872716148189995216279429580096387909740066703545356356999388375223285910900607144386182403174316402386129647681224455129478751523413993898,
  597728265281019309350998213985762438108070833975148446031320148966251411482883037574975166360961227187844472660091756424307083588311170073055534346270122690873225061687372221817008527918310878230261099850675177232450322036679555179953624521873207001878822691057759857578628828638812516216439221890627884809504840973966638793292695625415010046934893823818599895607358703097124644115256671920557491161273054089449580,
  747365027890053512932109184058919350016651731799466955871184137134805372015331518069091584942534265707344178464391486408396587571720722970347057829245303214469771328603295634814060484910894942911288878928440884070886322192792444464037195643426885311882096104856355269776443168155749999003239579736333740663489151636456018338342462013304729944373370371284884375546231435656180293239710315131346756482739187667131504,
  610615180055577983449474468682842948283083308591502324605769919026035893819049178492492737784362524228844604220191244821427168978041636870848359155772640025177430645444061245285897443180505740683220303023294037298560353826947914358638836200668234793951728395159031986108446685552395365923605656576574303535854738960784048952589071827729686238790630782607649035736683584803608582925225018030298844395503190322115709,
  307434482210001217361705813695475302967197486197376883225410022122140183444514660554492589101349129095470701043927496558967672981564009369417124540080571224759402967918994602265470189070415025743471991978477234681274756609362993264264334284219517216813709127059124087527887898952491161830041924386073671381673813231004522623439966887543606608724438050075125504458418139402984085570979475806320593611429054434544211,
  386566512460797453530089462144151582135324287207567136049105620368808317586949585513114942261646521698009093689695569897177215684946165261782180257375610532333978885791114071864442212397299260419497356119403831620091343834918020841286198217033617036255734216019888928460412043464595162215677314228641641027191143466918158517547316038848833919446171650450510372794585580215302361728013175745016017520318401230693871,
  2014319596370124375838648836866250956043215198660601916831357231169716214544089202611666404991899914935230443331202872769916823003286305791150861522062246359433882655984389005878850592188642898741954372746927718490344055389746293727698986642909692425324514441503654655281765617812632316579751965876126996710233952492889401081617488508018519521332115584835511896264241276143854031265588405688079464586515989405928,
  36615143082568342943943386]

private def model : ClippedChartReplay 64 577 37 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(-1336967437679/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 577 37 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 839543755218829508999302968854105688524125801570759618985528335373711012401664266015844628332978772764479104061312097059220227267707459734755565748584922244599865476333274727881530961614616948775657258864508874802584917193153681633566748265316608 (-937170302906783738439/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 347580307147954480651704956228937402133127289817728465428391779286371635685035484609080801951005818443547626001757013617522280487830897319765840765373661143911567296689470083507888099417374953863791025430482663988490886935920605724881251804807427 (-941086196461717030053/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 832383662158348162111036251430130778534523916010435785879992106700439343384657987388063126686396275909481101135092952135384027845856181549891454859488343428245674700061252881687042410027394971054571303553003542629932031970389443771595391125655681 (-938653419096048219891/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 869315215455863763607638701650348272347969442840588117671220158368581080153213268148992932606574173728250236658139622793242746560251010907839571740245182595673710353851176750304733227578262747543174821032002527445029239265621974438408047036924033 (-234900953057935206261/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 334735184797884085321416174443288956697330511477358990029854068728580156568955558902735281756187089091223947729197259999228869541788755429375748892556438213612190614049694067345042827040234458521310883998271536361006615140914030919506871921565826 (-3733053793649924637/1000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 292948848148468342464404486654566211306651932385859774311145760416087436882490540882235209400454618388305206296210862227762474013417119462427095155366506990161186615406534602700473299064430880155635253904628532710891468878605979898134675672649857 (-941367046100612024667/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 706348395730721196956640285276923391488648907560813491018278602488455054261873378655833467162295484741022025196752495905064477610337450655372915313383638621928222483465793038892773846871034785901153208089311976233608825592759496019692194019311877 (-375225583660885461891/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1100124523822567306268684183900631410363575734761907776627167066264057303215562913569141391882837091225704572684151943892719438050836054980354753360642151878138826666074928364490438636152019932442000137327688177621275538732831569562569504351109250 (-933630889173862917429/250000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 436071214123527103344390637124758437068858556567318667282252596572319249194711319330737842579394384663699486650494829415492612905544683209911627336047899876566364423949453619436775150057565857044117637974696461764017897709785227613207759911899266 (-232995315221433460047/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 401902146274145607410765001639988228641429489501856001805620282643430649917942758176551684564175701999832306106464205981803526794709498158094252686835665747032692115310457594651041662592813135597368805498489271240557356326800846595777159912947841 (-376403805887980067589/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 744473419423995728748485336584457492202516898666777050172187113263459448017282594935232700294269227826104568714644161990697755670206230565899861373865949537840449676773419355822055088889932428602941350938717220617522262136088502622405522609258763 (-463908567478523544117/125000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3003992883109956917559267438176669253625886325689797704734359965914023758721251647819822284057752536580990354178064442427594500814387663639011438092872763144290007871527064690049645103531629095826729585224614510445753959379312758535347440513384579 (-936194235787373456769/250000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1223708800054415183539372430116223206167711070221237260283806386599028178733325475209614075588486142629536802960112441326457902057800010672366586202697518600336224875045637183427564400969661581092803591322633087271489557209714622794373107222982787 (-1880428371512545516821/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1361797570493660049716892352135155182173690287642686916439372267497047369756555951651918508266063206275229586743104923946253067773879342379749313734651390625932820352565161495004820044544051370095810551483400782359125075983364539606396977698136194 (-468396022820310530181/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3009850577507653291875612708232193006061729551633004286259462692024180943131868025658478070794822217697991948437438927433960389503810683992362774174499379126443396133594171516135233853462191133598250320318670794227548127884785931747171598019232016 (-2942043432012674589/781250000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3176174742499750645335351033160186561883494963883281423406447048993565297374547250139275782470460292945820752803903526680421663682101093547797251437315780476935219997261610964628448689500450259450718359013410113048934749941360476480102706414780689 (-58737794672241814653/15625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1525578929856868650994145377859335578989110695933315474127565839238567253426086795750531038696754277236785289858261691281334566034190943025027282075511370772223578675533471347765693954814137724918420582127723107286305151843486910448219529802580242 (-75319213131375718761/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2408633275769924491775438032089193470801201806206560127886393381894668762738137804986769484631252073732989406326506887356685549744703979365088945776785819199719071523043511769038871610814524393486245382405342216937204108809172092619486296515969299 (-376313116603135790397/100000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3143903115460495342779275356463327466627057275180363917274884596781784168736616597275445504403130705376578504417353003228903677826686086966849096203917871236796941788173467268828907488975772944734764373318261631094500223293833250788181578822353164 (-1874456539249926357903/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2136574458009513889935033603916648477712140347373130029964469780879754418023789428564159689694245819477428607325501156489325472187325802413748138337500478375108540895959391986117318391724323055417959774084204272168164926051416384568924825259749645 (-235304451245270265039/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269515509957194106747973914416627796595802418657516166344335817908807262003958601808094941258382955714745780548854949984316289231410928276158307326252298795104258852712384894513142374730336472672493329251435878803334051759845245416520205283586177 (-1882860370342158029049/500000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2515592134313023952912524951316846663732164382760096321740035373975575263794266443057377481289956657848585113706708613723241839083193667849065634730845341030924981812870679724027117955877091500189650456927891114485182223318201237407585001300459794 (-1877540914379728615569/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3239747774431347222671853302595599954153055782366350795543136790299776888035744160362013954085278130366110156132798678167368099914550975172774117537703613691815239882278981779540062043264533470488580548130724012856184266197526107970486211148939539 (-1865717570620647999891/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2883952474220664633946683822297204368946039383856191927624673646550496761044430334555054439102012551797122076951660264606287186470085250893886611364455367585942753493003567136062284946051494335097870783309663206772356236253888834675338852778098818 (-186420236251464947331/50000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2854755557195976232806421484733459450037336719071018231067278497994615934742200868308689255264137275243351094980517212368916148088145056666982638023435054796794298886124886239942009320009558334896773948252720691788514261415562303119862566102945923 (-1879353322786580918637/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1425942905601502842024287076150765397614188683106168344011369414726017647592209465384451006410548006182664302131314468721404213975691931116106573931192675968196285682608971440061760531545771025673774058272905032057909922923897693568464176304521485 (-1880686613589194957331/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1528701488084378938734628571717529146403898414321079351789915988320314909445779669018357506054649993661186680150217729480316970730667220381707352522391495693352175889689466525234277579460414634715211533556002421266062763061755693820246170084253826 (-1871027063065925307351/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956461348759467027146988253633715714157678624071179434550701136701436505003044878090132122556565271663712066344889848703015871779657864570427959877963547032530383655256554499099352322132524637002518189126497081624660049566924476646706666423615760 (-940238810200278179403/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2099335368593213928689855801643104206686378279766475275271558787322530741734209439254307587939495949164631579416229756496015222597161986073120353393786415204057194946498405238860744396756980310361373497487207606474092291101887678993187722170892562 (-235038472331320120809/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2833494098285042840062849309789143807068739942826416372798851536611472568359554276736108690061231840073080525180920067092753181369608446790301947302642337095850071813909528606238226814091886439468400595272398526422925228930911942068256511946031379 (-1872200651395469796543/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2196444866551802532023575336773583094672813945151013920689037968892973004599507867103773036264389630998396736127507190537307304937598383224826880282833639814309803134626035147617545423031853767824134686976967441679726238528420249196295819303805058 (-14629579105274017617/3906250000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1599702740188065650068127119836503851237121454923338577329453347051083871195297457911278456802946355900446309551959302364776629375756293097504304890003148173260734778173920495721060422405934303193882317990688509092635717088568550025861267792150797 (-468759366058669101723/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577755037473654237068661598609074506152237575901854618888180559205185723166251069219106465018558192741785536222947787851912179091250174815432242207870502642334293063475821553565005611985159254374066032912412184473099813754510717814101238409674883 (-1865779462708364453973/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1467554649669889586217353561870456597658277465621358838987877271626244057872844718145979537738004222142260317009572755308554103533818765328446979823988780521795124158925690262687366559257338252118135730650674288195297858326546577655166387099697421 (-937356101530351302789/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1319348391534525218490976161735910144595740593675294783584054538494089138477200313868660185817818581286807791644493047423416577653752686923136478830890680805158204418737497684043715011113125823034933153468315113094436081610822634893953594877124738 (-934577487767401837953/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2518026298191133354812183871392090015431399442784448357542516864997289947140574530686581086231123257592938392222896189543941805681421209576385735057408558133943528601291467359591884925862622328083255209448117801566924577266539629957690065346789654 (-234504248898566227551/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2407806077323208419803360723447143847875889661301152407369238241100421533611754380856035492788488866697853609558464156379870981613107199706798715345867378635133743563704710752909501110689586777648997111811508212031954712402760050283808742041706626 (-936263582634547211817/250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1590981055450652985941434096449903152665186874640048448432099079061744875922679887094212984007895225342675564003720475816321757005158735195308130565621396629585170023385442425138810907323612283467873649803589297474224471605349211129529505100861714 (-467374023031976919447/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1491464326141000606839293092226102305720022644312611594599202848570595683192383526454888764101096665905413587094575849441924463797666983131929912897954074511259465184121939845761278678337631125087494380401530361071200799003292856162718447807299858 (-74805008227671136047/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2629119429870343862914667181947483393597363135466717382821378478208190707267893571123919549985740924042258531866179689245209895054570883110083157194297780162130578215885747077339592346668485338082469001299167345993646780456945842953822261305311507 (-470457506416084745289/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1598275081832282256307227948091604908826913564327049756160846780562740450060844223791740289832412767348043000725154112927428156710621917283271160406030867445579546911539416245988956810800699630247130260338629724116425890171106555258422588811444354 (-234763399777973231901/62500000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090732628842024893694242124229570851102289931229877661104400942870418330379457537859807685014221265115813768547824869176543829133720197609289346716909128341736366481698905114033754148261457373755416297458737647578045860593163834377097754504495362 (-1876563144352774659/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3228682308667708201899617043419451061667596989334088638140384249611683478725250039975402741267789838493287239629885708706543760135868384850337091999722864767880293430551472219198496959380934173052687984527205102629508097770729156577880175380840578 (-929672578628864103/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3235467742667242019762849097121183872649078099506382548947402622651711109999835508665223587582368796521363786721581987958706033391527560488029080872894825808737769941126255887504878271247225814666351363539261763105818513366836222684091354413424769 (-11645329987370850981/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1842316257386163208442814659710801968587002476617152996116718197634051874176489958768036919932435474975968297849849251656762534463120096169400377563394480812572130796269450579596539259375188336562669280965447369463384389004227886438324186294833282 (-234969535566743188971/62500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 111178384004192494791327699633754317797345537700654203734660844029191828546624071630331582966583099641408543244385852647637802347455251273029868981229327608918112184974709110388398187480054183877482367078566679976800444825113318937585331113722125 (-9406725214821077829/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3051865788543091967175060104933499902728212686277398382282230263462027326715533905194731529103689224467989004086121970181967294948931712198947697415781483371384031033520154508253542134393228568106096092991656939575472521493244303998998847621525634 (-1878909603445602111/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3027339971910224424507073006563742045797710441266571063138200032534024110106726521671047520829885076230217154252402042058798482957569475553879828048313551286319008689198380216164643544435603142775356225111233759770032083234108397565227139308880144 (-375938584776822303/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2420205719005913005998801044690737216838590023614235400517849839013788605439965870474659865989869158073303276837997030244922088106656700559718195478403486223106306241586574205572941841711540079515513945284225190696774487392257021653398532755718416 (-941502018340750020399/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 156875901822463893422106474965406538282819647325335055250718189463111589657784317899180312733345672136948863659980220081942167422796452847519693617691756491621751993885921955042129158190384546263023632275338967594254034683771491997603157000487184 (-940310272819918308831/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2897688870468642580312841653174434636155652134612727661233745836686615011660734834574748111718100693328119551894953509601168036541720201257990174927839180322322696336132953684985506205437647361340058572661153877973054069236247455597321666353975568 (-1877010300376323414861/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 202519632727438032139419045170188462025279573290696132086791530025422628356683735265898001397160783694573697626636411801323972196223413062505964789259383491150121769439251127630437656803471091028422412069706104046693568230584984500786883917893761 (-931474437585143676723/250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 772639424951656730749531863618415273502464838587169823158970583268738944938572082703824431705050819412864995031889933199957095745317993296522318766981593726344513223064445302935830145272677498013030123739436095913669077951012490078669020308512898 (-934852627837995183867/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231735503916957419167898977691145283034734928433242132282226543612306697298590845222923895516299068453235683311200602689224380152091778448988032018597460523076715377924362301693717862068176825696348178376225316864992522408511210270075312126689410 (-93055174380606579339/25000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1495268480468820961678095453264713096840878678375488248442480319925119172718775693685783960079491129586272081718842305654383883557270671092279009885345059862499456719210408132100399188602701160161639490851216750698733765430833561584105073779220610 (-1880850105141192676527/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 763507162434926208314767387353677347204767979096279138295637384361210727768583945109644478681697852817284431812069728203711126534558165216468805944346239743715696906935497528260940373248527957765892230349367842016434391089674791854017584855875714 (-936366692720571473517/250000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 981383153541912526133946721621707878230109742975663573193417239406669957704373362812264342706205877129015950808510137064863830309639456956271321256067338311090902632260625161386563533872535555887838170125775881295082015456300641382353342192119938 (-463347931452651078459/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3134348007059766901686371471447298165926278890409473055511335111348810157200759703931766371014615436037732249226560197651425678962424927297772280543163647523852487942200232309347719368287329111847867437589626381337840894122175719998990597276074114 (-466860539193995615481/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231176797238889711577960874921250419046826872920092884120578857744185476466389012533312438629255387275885250137116396477488186752723036713707669318736867829766957306764226396839123238771254664120503642314258523493795745780286636118270095583690882 (-930390840353663943/250000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 812929677956559126801883536832731681970347565620104400674862552925840003426970974771425269665261555304423344208812713959127032828624670715410431496324315724123118892722116337307254253033916686682736169209990237924124073333121450772706923937734786 (-1869530768535544602627/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1685233595740997715000708656109375468160756862390268114136599933781701992227936812688803497001525617800466949248336657309964684690036387376744841935509539127786929426487410012302344169591593586966265200241472463698533748198166703901573898684326018 (-1881163740811310865939/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3116020396358506292532039276570211088593548182753996380966191208953093274631807610973267497244678654884045712157622521870540979399774143198229151317862929628575878405944930148775118070253233624242306129419893855028013317803077758937973401406759042 (-1858205347104360481617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 920374285722934962408385517647136169794588239550167639215695542888062141690989196652625563638436210600068410221969297657025972820705509618606231827603210116309903968092577264169649115890635897055778131309460732518638604119948559015273355964747905 (-468921298296846345993/125000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 782689346907781608035200932627022811328655846486248458187521172671121085149742711165141975290277082429576752845092195933297408217378794842539344374784079671443487155898911464259909120796059336626483643581972071117219084638404295344926178727067928 (-92766943919782180689/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2898822563156888818567579614251406923241458581252869446965697063791930567254578906252081434055453469650242867409064829377658048612587407264730038910497300947938675887059543538266142527428837030446403605262519668203680520452598635122031384434999571 (-934699384277865862941/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3172156768912244417504099409405857928711526167227227030256425329005702711003097175402626542160459506218483700490704269940712373401431614254744268992749515259494158672803338389781378820613923479108654990663742916925783981068241894797645148990554242 (-1861989623956137101577/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 922521724980430391578033434104806235592558161933762702752701685523466013579398374082596951256978578152700996500910756367805722647158922342878790879232235655450904501768408445776097861672641770312235186030677688330870216906206743455244578193072258 (-470448151141442420373/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 120155224481388351492150866880910653247561621194704902464606890682795266414445497181043802911735989493563683921947704670129112245077466718051247934875149711073530389376611061110682754687912325690091964155040898762109611184397606401203548226224399 (-46863624796877711499/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1616125877407728997268656998226429013809629121877778698416341027727237195907201325749800715773751559195582331747615851678500803059458049319238398924617876186419582794618839941427691489712375994857991412590570140038497596848568298581367121315266832 (-9413898287251940859/2500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 119233918471601801150004865922066422394212684270001846594019239008822575023623764481325048735602126499518698148862907478967497347268105773868484536350087080420791495054623311641041762739402044297609789522313986639326419116412271362128599414898957 (-464473098717000348243/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1657222204797999234359227902065315792645471281635791554853128440881302542975561104971490338411867485052040725541006323426114293497879565834686945453910985324783585393267727141487114719870255890506299672086287502022593127196275513952310477992456464 (-75116656350081846939/20000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1943102748553583205118933162053144019673245914447547161289178096906381485134518030578927082920519905981046636773735934208474499703640460659687811052189841132643381218722029212806630522750461667298350781204902583631009539815920419510165504616280194 (-932187019804645604949/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 83048010678657474232317183677815292098958816362488241357838797696780902701551324728365901933401925884807574997515210087780212030045927133001841944347666885834324272912118406852843628646160576256202802969165143102834422468840949606656417952858384 (-1869105420209056735197/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1884954458926311569007567249826293520332017321212893114701518482343164506915553212685132759203843281039138890412167309949768550293529099746079884244118416245081458186755444439734521854651607097689720582504470975200546118017219398543469077298741378 (-23167789492618510347/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 119032862208291217333458722328690924112805853090477728336626548490580292527050099148515276888505626578426167643764200100155430844711139311394251855914436663315199004254717446624766420425148672349824799437048019070956396681324494662604029590044944 (-232770995795962746561/62500000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1690562329056261789269500450708164648550622518646338857650464856959808154866288947343627693053946403021904574804324342764223860088581751023184560631130278295181784813965985108025701124161023635607903808726913396724751538269357075647604719679099010 (-466273244293223392257/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2093480669592625175880996476596168240683068913871209150907673711807916024208297010620789746234203685539863411516999229498348226063289094820437258141661002943427702637049190864201211228049170882287425354478003896593138690894434547501276968070545538 (-374609099735481161043/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2863178822240586087610772319755673951722379811552449177149572389001142387881424788012298772911990916674011495504949800431037235804937377727742304080279222298290553898062131770021482281770333883013494082615920254665318087068451990633492429975650433 (-187527586404064302381/50000000000000000000:ℚ) true)))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 912198206057106524946557473297731788091494209636200624507149257688151863254351100976719386036730206569320727729555661157997721039550457496164203354088815806953479722256791378802560416878358558309341542838597070014409397431062353647029142547235090 (-92826748346296091949/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1864190808967882784489684279425129654748272876459708858673657650072235504150184061326080629920608466429311710782023622067000798356673229018292038360747404547370641712608607214200550728570594506500320910936648801646867031032398080402536181492109441 (-936666054812896146843/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2687488675616499308962438424667100967918507282960616809849333623170214443600537219481577191694908838811707815515969016753168794995855063803229940558868964048077131005000206171107902395656695714391399229375565971414753521988651405496469283902124161 (-935831755526709947877/250000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1813493009639030126250535703539210677198679147191598310735368779163865772562904974215127131321012261498814602463413624436079369846749472996819561940048046070868145288575100713141787151876596002518915910280496795181629140741848710373446839891153026 (-931457852816961967923/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2233685727159436439747946247504065008413838520538543086566105822116063607518057195936776772337662235650196852698670696640443313104183828164480840791849951302080852651721916053672732634149409672105609895005484354801854010584903543486155325115531394 (-1869318335448478356543/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2846749850508294071119927765665501429347393740031133627024299657075086164796893900977007447006229945800510130591226355826123816443516360163154838311048709119478517075224839714321372854308810553927172109723968971935554832240300468555815115937435778 (-234651781726776480177/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1452531482917954498769046932902019098817945873263090793355836256010157530515886464264381734354031140498151608953067951087880418388041749752265640539896296124243717527087505788795335394177362090347319298110777949328049271123225887375327678595145858 (-185500981251040082751/50000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 904519909296851223750202013048947990781465037353288124180861338616665507410957430759295312097490098885118115263311153246447199968049674405455363605000999554852925538768485556122999752755733789533912912415382842007363935050667224769633228799402113 (-926302981893806313681/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509076740200471983466572856027224531212915647755325042104943951892013918325789429059703076594568260906581648551495436494736450116867760879149911550912568168853305325167355601306347229159202074384760168660901423006761456492651459511102549066203266 (-936246173231003006121/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2525878458218339818108379484612314056450368183245169346178817009089396226548081627070368081313989752986740938431899363025537261273661113650592603224002593728906256927433034851716080153310819656572405892493855332003356860324184600871743752014921858 (-93200938742433412971/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3046794112393602113455233007091991034942850043260459831741421909837147915039822888070314147664770621226169437074451152729675732937250761966478927852330223497969660142252989715626979056171398631822133839172339676568412717319368021119252240293978242 (-115476180923711002323/31250000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1766864652634088370862015362370583437067232524195359374022815553017968739739655938828570142222849751492743549147366499536856458529899474368145595302744758016580003932522013428650442960749563915725781951792911810754699424079395325661096183180271746 (-187339710944107262523/50000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1766864652634088370862015362370583437067232524195359374022815553017968739739655938828570142222849751492743549147366499536856458529899474368145595302744758016715980397931234299136704784108358869856466736601587006619928050339163275058763683156353152 (-234174639352852443561/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2710787238983608976843244520086808783161249264287094198866297096162075223889610721858322253702568721944791541585849591220993324026835342691399106981366755281273792166568178369482546250704014154111570721576851931512277641176524292508001905159221377 (-936140351849926118391/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1296652762534962905337601602692676066984829187063805266497346161348362539867158277661647924016472192931284304362246513500723631171527454037227752266702831563314853943139710784813715875281395983062041280496273076410361909181368723616559189534253185 (-116653952996216862027/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2215476161151182833761743777820054199169315130244004292585877326604045639238818808102593820598010904554521051480612418455660101868824976641144230365996490085691713350195417990457098850785923073966566171818802547007793262350097806705032271434559617 (-232543956061405985001/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3262813009387168560005192075008015637061871784003646440519057473926323012318406911035138980172747783893260806819097117322911810653853355050155005740470792495915867926241054484135869143935641388675230829595608645796171581287946826040907390250811671 (-187900048377943341531/50000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2614226471728369205123154647565003800306016486902772133883016335562296929278711318140575596121662194439162372063398420026502141910015272435796006253867486718234615005635657281565071655049432761878737696886493225599057857141716397741972993808957706 (-37641238762221994263/10000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2332655601144799192680708912950372628517658437205460500128133127517220853528455468410740583074163021033152738380519780644146203287959529267816370801055296034897605528407725467242092750607975299238308499788919595694415531942497764759400477807169666 (-1879083175530021878271/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2332655601144799192680708912950372628517658437205460500128133127517220853528455468410740583074163021033152738380519780644146203287959529267818390262684696067474723016702729478372375158523976827417154462625099069917402085718809059343113757598343296 (-1879083161765486765619/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2547632282273120034565462914079801218190354731602473873811986814695555298274278463967190175662644891209144060262049803458715983301074000257224675180331657990316440363630652433982072439136951908221241208165892432039412309367180045381284905780981889 (-29356137775734417/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2081797292475895879996153864531350645649209331122000349790378594272872102957874176710171082210773677327246774065205710097009240094464122506601551118164828780293208694537599208775646511201303023596938654723370014282087073818876095012290454671294593 (-922405977951362885859/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2225029602548303230339576666202035560165556541820455973328636683175512947703934925496558619728623053519483576229891336988042596467953960424410445307741298547015355923052743064128799714239678563352570454449426513425008156158227925704878980423262337 (-933328817182967596203/250000000000000000000:ℚ) true))))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1220407012892090371467134676854832110750089682402404356004651453152488603337427602351675643487826942907458245908135352684400908236371758304800543320281885157000908462786469425527451535293626306540108865151595695280412224290592232744437192304001290 (-376094932788013215897/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2127799481250500683076274378355637341308582135115153783038649215265374187311435178362303444765530781046152656350182114237213989793680564349522115759259568612815714394295180775511289221595948759876109859156912825262962516845229088889478590307430529 (-928920047399670577509/250000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3086211194117905197508921773838919225217338613103001063263147059893317743089107560886379792648514452652913917355832969425141291417563228392140626372599690910902251494680595318543334872714926160058590965464124482590565195067033241552430548027572353 (-926912541739402766103/250000000000000000000:ℚ) true))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 856728660993587268835713125552680418949580131175306374530623039003440436286913108241338107234044690898020942509917215865551667664128782654410483287964617195089048660452515916610716801898363237742773192408076657187261887907537332868020269722833026 (-235082815285818296199/62500000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1662964667571278066584974459244249901691480428516678727050825243327412541773387640284145977520223016593164044341395254729646741957451369132662915538428626352021657899264916033820884555569922611644975893356271084261842228819077241137255906603995266 (-58696190042208219171/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 818468636054977421816064299379596673499800974200309049607728802442947742543174031697726915011131549588107611661457355242180287525124469230668404867002193894924447150049167818254005944605208696799138833205431173101225089766395834777589018220417154 (-940379113360950346431/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1652568243287026160236982413119781311075358265655500844087680180229570193711505773294918872247519387818565629736180050420995427614492848506892171237003723225852846351815273021048842694873635875271298155775716153661610412657426710254096156791844994 (-231921502067372161923/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 824133687348199256137505791424160362975531210861409700236295794756306876558672746227287349285536326354954990757358810889351198775069654123339290519459834683927692284037341719615709038086590130762961763069265132571194917047442479746444329074204945 (-74483330225584653399/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1889815649823331974475047172932687761361278092109572737895126967341855134027902977040095234459395387298609604459774940677543429703912838548640255764758231172647267666130755573869030577914651303738090598073377352391117026500639218229330630020911234 (-934661635426235428269/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1586392341502782171336413178769521771923665001848822278174356127444192266089596598318089490734058733753128368844157420263377033995484899805927416525471676198846933163694293713211052919457180509862976526295294403002130881002607531373892851083686018 (-92666617245229311663/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1875587305182410144540740869462985665982439655399285934216166046621898120925164216712010549155432508769718080930526329418014666524888528496062800312916725191185160854204971911397558085580931425184909307017023230848102579058713632274845451201425538 (-465214054774801197627/125000000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤577) (j : Fin n) :
    Fin 577 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough256 : ∀ j : Fin 64,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough512 : ∀ j : Fin 64,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough576 : ∀ j : Fin 64,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough577 : ∀ j : Fin 1,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h577 : j.val<577
  · let offset : Fin 1 := ⟨j.val-576,by omega⟩
    have atIndex : supportIndex 576 (by decide) offset=j := by
      apply Fin.ext
      change 576+(j.val-576)=j.val
      omega
    have valid := supportThrough577 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 577 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 839543755218829508999302968854105688524125801570759618985528335373711012401664266015844628332978772764479104061312097059220227267707459734755565748584922244599865476333274727881530961614616948775657258864508874802584917193153681633566748265316608 (-937170302906783738439/250000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 347580307147954480651704956228937402133127289817728465428391779286371635685035484609080801951005818443547626001757013617522280487830897319765840765373661143911567296689470083507888099417374953863791025430482663988490886935920605724881251804807427 (-941086196461717030053/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 832383662158348162111036251430130778534523916010435785879992106700439343384657987388063126686396275909481101135092952135384027845856181549891454859488343428245674700061252881687042410027394971054571303553003542629932031970389443771595391125655681 (-938653419096048219891/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 869315215455863763607638701650348272347969442840588117671220158368581080153213268148992932606574173728250236658139622793242746560251010907839571740245182595673710353851176750304733227578262747543174821032002527445029239265621974438408047036924033 (-234900953057935206261/62500000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 577 37 4 :=
  .split 1 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 334735184797884085321416174443288956697330511477358990029854068728580156568955558902735281756187089091223947729197259999228869541788755429375748892556438213612190614049694067345042827040234458521310883998271536361006615140914030919506871921565826 (-3733053793649924637/1000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 292948848148468342464404486654566211306651932385859774311145760416087436882490540882235209400454618388305206296210862227762474013417119462427095155366506990161186615406534602700473299064430880155635253904628532710891468878605979898134675672649857 (-941367046100612024667/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 706348395730721196956640285276923391488648907560813491018278602488455054261873378655833467162295484741022025196752495905064477610337450655372915313383638621928222483465793038892773846871034785901153208089311976233608825592759496019692194019311877 (-375225583660885461891/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1100124523822567306268684183900631410363575734761907776627167066264057303215562913569141391882837091225704572684151943892719438050836054980354753360642151878138826666074928364490438636152019932442000137327688177621275538732831569562569504351109250 (-933630889173862917429/250000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 577 37 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 577 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 436071214123527103344390637124758437068858556567318667282252596572319249194711319330737842579394384663699486650494829415492612905544683209911627336047899876566364423949453619436775150057565857044117637974696461764017897709785227613207759911899266 (-232995315221433460047/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 401902146274145607410765001639988228641429489501856001805620282643430649917942758176551684564175701999832306106464205981803526794709498158094252686835665747032692115310457594651041662592813135597368805498489271240557356326800846595777159912947841 (-376403805887980067589/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 744473419423995728748485336584457492202516898666777050172187113263459448017282594935232700294269227826104568714644161990697755670206230565899861373865949537840449676773419355822055088889932428602941350938717220617522262136088502622405522609258763 (-463908567478523544117/125000000000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3003992883109956917559267438176669253625886325689797704734359965914023758721251647819822284057752536580990354178064442427594500814387663639011438092872763144290007871527064690049645103531629095826729585224614510445753959379312758535347440513384579 (-936194235787373456769/250000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1223708800054415183539372430116223206167711070221237260283806386599028178733325475209614075588486142629536802960112441326457902057800010672366586202697518600336224875045637183427564400969661581092803591322633087271489557209714622794373107222982787 (-1880428371512545516821/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1361797570493660049716892352135155182173690287642686916439372267497047369756555951651918508266063206275229586743104923946253067773879342379749313734651390625932820352565161495004820044544051370095810551483400782359125075983364539606396977698136194 (-468396022820310530181/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3009850577507653291875612708232193006061729551633004286259462692024180943131868025658478070794822217697991948437438927433960389503810683992362774174499379126443396133594171516135233853462191133598250320318670794227548127884785931747171598019232016 (-2942043432012674589/781250000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3176174742499750645335351033160186561883494963883281423406447048993565297374547250139275782470460292945820752803903526680421663682101093547797251437315780476935219997261610964628448689500450259450718359013410113048934749941360476480102706414780689 (-58737794672241814653/15625000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1525578929856868650994145377859335578989110695933315474127565839238567253426086795750531038696754277236785289858261691281334566034190943025027282075511370772223578675533471347765693954814137724918420582127723107286305151843486910448219529802580242 (-75319213131375718761/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2408633275769924491775438032089193470801201806206560127886393381894668762738137804986769484631252073732989406326506887356685549744703979365088945776785819199719071523043511769038871610814524393486245382405342216937204108809172092619486296515969299 (-376313116603135790397/100000000000000000000:ℚ) true)))

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3143903115460495342779275356463327466627057275180363917274884596781784168736616597275445504403130705376578504417353003228903677826686086966849096203917871236796941788173467268828907488975772944734764373318261631094500223293833250788181578822353164 (-1874456539249926357903/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2136574458009513889935033603916648477712140347373130029964469780879754418023789428564159689694245819477428607325501156489325472187325802413748138337500478375108540895959391986117318391724323055417959774084204272168164926051416384568924825259749645 (-235304451245270265039/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269515509957194106747973914416627796595802418657516166344335817908807262003958601808094941258382955714745780548854949984316289231410928276158307326252298795104258852712384894513142374730336472672493329251435878803334051759845245416520205283586177 (-1882860370342158029049/500000000000000000000:ℚ) true)))

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 577 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2515592134313023952912524951316846663732164382760096321740035373975575263794266443057377481289956657848585113706708613723241839083193667849065634730845341030924981812870679724027117955877091500189650456927891114485182223318201237407585001300459794 (-1877540914379728615569/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3239747774431347222671853302595599954153055782366350795543136790299776888035744160362013954085278130366110156132798678167368099914550975172774117537703613691815239882278981779540062043264533470488580548130724012856184266197526107970486211148939539 (-1865717570620647999891/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2883952474220664633946683822297204368946039383856191927624673646550496761044430334555054439102012551797122076951660264606287186470085250893886611364455367585942753493003567136062284946051494335097870783309663206772356236253888834675338852778098818 (-186420236251464947331/50000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2854755557195976232806421484733459450037336719071018231067278497994615934742200868308689255264137275243351094980517212368916148088145056666982638023435054796794298886124886239942009320009558334896773948252720691788514261415562303119862566102945923 (-1879353322786580918637/500000000000000000000:ℚ) true))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1425942905601502842024287076150765397614188683106168344011369414726017647592209465384451006410548006182664302131314468721404213975691931116106573931192675968196285682608971440061760531545771025673774058272905032057909922923897693568464176304521485 (-1880686613589194957331/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1528701488084378938734628571717529146403898414321079351789915988320314909445779669018357506054649993661186680150217729480316970730667220381707352522391495693352175889689466525234277579460414634715211533556002421266062763061755693820246170084253826 (-1871027063065925307351/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956461348759467027146988253633715714157678624071179434550701136701436505003044878090132122556565271663712066344889848703015871779657864570427959877963547032530383655256554499099352322132524637002518189126497081624660049566924476646706666423615760 (-940238810200278179403/250000000000000000000:ℚ) true)))

private theorem packedTree12OK : packedTree12.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 577 37 4 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2099335368593213928689855801643104206686378279766475275271558787322530741734209439254307587939495949164631579416229756496015222597161986073120353393786415204057194946498405238860744396756980310361373497487207606474092291101887678993187722170892562 (-235038472331320120809/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2833494098285042840062849309789143807068739942826416372798851536611472568359554276736108690061231840073080525180920067092753181369608446790301947302642337095850071813909528606238226814091886439468400595272398526422925228930911942068256511946031379 (-1872200651395469796543/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2196444866551802532023575336773583094672813945151013920689037968892973004599507867103773036264389630998396736127507190537307304937598383224826880282833639814309803134626035147617545423031853767824134686976967441679726238528420249196295819303805058 (-14629579105274017617/3906250000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 577 37 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1599702740188065650068127119836503851237121454923338577329453347051083871195297457911278456802946355900446309551959302364776629375756293097504304890003148173260734778173920495721060422405934303193882317990688509092635717088568550025861267792150797 (-468759366058669101723/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2577755037473654237068661598609074506152237575901854618888180559205185723166251069219106465018558192741785536222947787851912179091250174815432242207870502642334293063475821553565005611985159254374066032912412184473099813754510717814101238409674883 (-1865779462708364453973/500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 577 37 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1467554649669889586217353561870456597658277465621358838987877271626244057872844718145979537738004222142260317009572755308554103533818765328446979823988780521795124158925690262687366559257338252118135730650674288195297858326546577655166387099697421 (-937356101530351302789/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1319348391534525218490976161735910144595740593675294783584054538494089138477200313868660185817818581286807791644493047423416577653752686923136478830890680805158204418737497684043715011113125823034933153468315113094436081610822634893953594877124738 (-934577487767401837953/250000000000000000000:ℚ) true)))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2518026298191133354812183871392090015431399442784448357542516864997289947140574530686581086231123257592938392222896189543941805681421209576385735057408558133943528601291467359591884925862622328083255209448117801566924577266539629957690065346789654 (-234504248898566227551/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2407806077323208419803360723447143847875889661301152407369238241100421533611754380856035492788488866697853609558464156379870981613107199706798715345867378635133743563704710752909501110689586777648997111811508212031954712402760050283808742041706626 (-936263582634547211817/250000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 577 37 4 :=
  .split 1 false packedTree15 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 577 37 4 :=
  .split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1590981055450652985941434096449903152665186874640048448432099079061744875922679887094212984007895225342675564003720475816321757005158735195308130565621396629585170023385442425138810907323612283467873649803589297474224471605349211129529505100861714 (-467374023031976919447/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1491464326141000606839293092226102305720022644312611594599202848570595683192383526454888764101096665905413587094575849441924463797666983131929912897954074511259465184121939845761278678337631125087494380401530361071200799003292856162718447807299858 (-74805008227671136047/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2629119429870343862914667181947483393597363135466717382821378478208190707267893571123919549985740924042258531866179689245209895054570883110083157194297780162130578215885747077339592346668485338082469001299167345993646780456945842953822261305311507 (-470457506416084745289/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1598275081832282256307227948091604908826913564327049756160846780562740450060844223791740289832412767348043000725154112927428156710621917283271160406030867445579546911539416245988956810800699630247130260338629724116425890171106555258422588811444354 (-234763399777973231901/62500000000000000000:ℚ) true))

private theorem packedTree18OK : packedTree18.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree14 packedTree19

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree19OK⟩

private def packedTree21 : ClippedChartTree 577 37 4 :=
  .split 2 false packedTree11 packedTree20

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 577 37 4 :=
  .split 0 false packedTree4 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 577 37 4 :=
  .split 2 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090732628842024893694242124229570851102289931229877661104400942870418330379457537859807685014221265115813768547824869176543829133720197609289346716909128341736366481698905114033754148261457373755416297458737647578045860593163834377097754504495362 (-1876563144352774659/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3228682308667708201899617043419451061667596989334088638140384249611683478725250039975402741267789838493287239629885708706543760135868384850337091999722864767880293430551472219198496959380934173052687984527205102629508097770729156577880175380840578 (-929672578628864103/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3235467742667242019762849097121183872649078099506382548947402622651711109999835508665223587582368796521363786721581987958706033391527560488029080872894825808737769941126255887504878271247225814666351363539261763105818513366836222684091354413424769 (-11645329987370850981/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1842316257386163208442814659710801968587002476617152996116718197634051874176489958768036919932435474975968297849849251656762534463120096169400377563394480812572130796269450579596539259375188336562669280965447369463384389004227886438324186294833282 (-234969535566743188971/62500000000000000000:ℚ) true))

private theorem packedTree23OK : packedTree23.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 111178384004192494791327699633754317797345537700654203734660844029191828546624071630331582966583099641408543244385852647637802347455251273029868981229327608918112184974709110388398187480054183877482367078566679976800444825113318937585331113722125 (-9406725214821077829/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3051865788543091967175060104933499902728212686277398382282230263462027326715533905194731529103689224467989004086121970181967294948931712198947697415781483371384031033520154508253542134393228568106096092991656939575472521493244303998998847621525634 (-1878909603445602111/500000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3027339971910224424507073006563742045797710441266571063138200032534024110106726521671047520829885076230217154252402042058798482957569475553879828048313551286319008689198380216164643544435603142775356225111233759770032083234108397565227139308880144 (-375938584776822303/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2420205719005913005998801044690737216838590023614235400517849839013788605439965870474659865989869158073303276837997030244922088106656700559718195478403486223106306241586574205572941841711540079515513945284225190696774487392257021653398532755718416 (-941502018340750020399/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 156875901822463893422106474965406538282819647325335055250718189463111589657784317899180312733345672136948863659980220081942167422796452847519693617691756491621751993885921955042129158190384546263023632275338967594254034683771491997603157000487184 (-940310272819918308831/250000000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2897688870468642580312841653174434636155652134612727661233745836686615011660734834574748111718100693328119551894953509601168036541720201257990174927839180322322696336132953684985506205437647361340058572661153877973054069236247455597321666353975568 (-1877010300376323414861/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 202519632727438032139419045170188462025279573290696132086791530025422628356683735265898001397160783694573697626636411801323972196223413062505964789259383491150121769439251127630437656803471091028422412069706104046693568230584984500786883917893761 (-931474437585143676723/250000000000000000000:ℚ) true))

private theorem packedTree26OK : packedTree26.check model ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 577 37 4 :=
  .split 0 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 577 37 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 772639424951656730749531863618415273502464838587169823158970583268738944938572082703824431705050819412864995031889933199957095745317993296522318766981593726344513223064445302935830145272677498013030123739436095913669077951012490078669020308512898 (-934852627837995183867/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3231735503916957419167898977691145283034734928433242132282226543612306697298590845222923895516299068453235683311200602689224380152091778448988032018597460523076715377924362301693717862068176825696348178376225316864992522408511210270075312126689410 (-93055174380606579339/25000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1495268480468820961678095453264713096840878678375488248442480319925119172718775693685783960079491129586272081718842305654383883557270671092279009885345059862499456719210408132100399188602701160161639490851216750698733765430833561584105073779220610 (-1880850105141192676527/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 763507162434926208314767387353677347204767979096279138295637384361210727768583945109644478681697852817284431812069728203711126534558165216468805944346239743715696906935497528260940373248527957765892230349367842016434391089674791854017584855875714 (-936366692720571473517/250000000000000000000:ℚ) true)))

private theorem packedTree29OK : packedTree29.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree30 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 981383153541912526133946721621707878230109742975663573193417239406669957704373362812264342706205877129015950808510137064863830309639456956271321256067338311090902632260625161386563533872535555887838170125775881295082015456300641382353342192119938 (-463347931452651078459/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3134348007059766901686371471447298165926278890409473055511335111348810157200759703931766371014615436037732249226560197651425678962424927297772280543163647523852487942200232309347719368287329111847867437589626381337840894122175719998990597276074114 (-466860539193995615481/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231176797238889711577960874921250419046826872920092884120578857744185476466389012533312438629255387275885250137116396477488186752723036713707669318736867829766957306764226396839123238771254664120503642314258523493795745780286636118270095583690882 (-930390840353663943/250000000000000000:ℚ) true))

private theorem packedTree30OK : packedTree30.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 577 37 4 :=
  .split 1 true packedTree28 packedTree31

private theorem packedTree32OK : packedTree32.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 812929677956559126801883536832731681970347565620104400674862552925840003426970974771425269665261555304423344208812713959127032828624670715410431496324315724123118892722116337307254253033916686682736169209990237924124073333121450772706923937734786 (-1869530768535544602627/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1685233595740997715000708656109375468160756862390268114136599933781701992227936812688803497001525617800466949248336657309964684690036387376744841935509539127786929426487410012302344169591593586966265200241472463698533748198166703901573898684326018 (-1881163740811310865939/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3116020396358506292532039276570211088593548182753996380966191208953093274631807610973267497244678654884045712157622521870540979399774143198229151317862929628575878405944930148775118070253233624242306129419893855028013317803077758937973401406759042 (-1858205347104360481617/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 920374285722934962408385517647136169794588239550167639215695542888062141690989196652625563638436210600068410221969297657025972820705509618606231827603210116309903968092577264169649115890635897055778131309460732518638604119948559015273355964747905 (-468921298296846345993/125000000000000000000:ℚ) true)))

private theorem packedTree33OK : packedTree33.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 782689346907781608035200932627022811328655846486248458187521172671121085149742711165141975290277082429576752845092195933297408217378794842539344374784079671443487155898911464259909120796059336626483643581972071117219084638404295344926178727067928 (-92766943919782180689/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2898822563156888818567579614251406923241458581252869446965697063791930567254578906252081434055453469650242867409064829377658048612587407264730038910497300947938675887059543538266142527428837030446403605262519668203680520452598635122031384434999571 (-934699384277865862941/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3172156768912244417504099409405857928711526167227227030256425329005702711003097175402626542160459506218483700490704269940712373401431614254744268992749515259494158672803338389781378820613923479108654990663742916925783981068241894797645148990554242 (-1861989623956137101577/500000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 922521724980430391578033434104806235592558161933762702752701685523466013579398374082596951256978578152700996500910756367805722647158922342878790879232235655450904501768408445776097861672641770312235186030677688330870216906206743455244578193072258 (-470448151141442420373/125000000000000000000:ℚ) true)

private theorem packedTree36OK : packedTree36.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 577 37 4 :=
  .split 1 true packedTree35 packedTree36

private theorem packedTree37OK : packedTree37.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree36OK⟩

private def packedTree38 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree32 packedTree37

private theorem packedTree38OK : packedTree38.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 577 37 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 120155224481388351492150866880910653247561621194704902464606890682795266414445497181043802911735989493563683921947704670129112245077466718051247934875149711073530389376611061110682754687912325690091964155040898762109611184397606401203548226224399 (-46863624796877711499/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1616125877407728997268656998226429013809629121877778698416341027727237195907201325749800715773751559195582331747615851678500803059458049319238398924617876186419582794618839941427691489712375994857991412590570140038497596848568298581367121315266832 (-9413898287251940859/2500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 119233918471601801150004865922066422394212684270001846594019239008822575023623764481325048735602126499518698148862907478967497347268105773868484536350087080420791495054623311641041762739402044297609789522313986639326419116412271362128599414898957 (-464473098717000348243/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1657222204797999234359227902065315792645471281635791554853128440881302542975561104971490338411867485052040725541006323426114293497879565834686945453910985324783585393267727141487114719870255890506299672086287502022593127196275513952310477992456464 (-75116656350081846939/20000000000000000000:ℚ) true)))

private theorem packedTree39OK : packedTree39.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree40 : ClippedChartTree 577 37 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1943102748553583205118933162053144019673245914447547161289178096906381485134518030578927082920519905981046636773735934208474499703640460659687811052189841132643381218722029212806630522750461667298350781204902583631009539815920419510165504616280194 (-932187019804645604949/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 83048010678657474232317183677815292098958816362488241357838797696780902701551324728365901933401925884807574997515210087780212030045927133001841944347666885834324272912118406852843628646160576256202802969165143102834422468840949606656417952858384 (-1869105420209056735197/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1884954458926311569007567249826293520332017321212893114701518482343164506915553212685132759203843281039138890412167309949768550293529099746079884244118416245081458186755444439734521854651607097689720582504470975200546118017219398543469077298741378 (-23167789492618510347/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 119032862208291217333458722328690924112805853090477728336626548490580292527050099148515276888505626578426167643764200100155430844711139311394251855914436663315199004254717446624766420425148672349824799437048019070956396681324494662604029590044944 (-232770995795962746561/62500000000000000000:ℚ) true)))

private theorem packedTree40OK : packedTree40.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 577 37 4 :=
  .split 1 false packedTree39 packedTree40

private theorem packedTree41OK : packedTree41.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1690562329056261789269500450708164648550622518646338857650464856959808154866288947343627693053946403021904574804324342764223860088581751023184560631130278295181784813965985108025701124161023635607903808726913396724751538269357075647604719679099010 (-466273244293223392257/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2093480669592625175880996476596168240683068913871209150907673711807916024208297010620789746234203685539863411516999229498348226063289094820437258141661002943427702637049190864201211228049170882287425354478003896593138690894434547501276968070545538 (-374609099735481161043/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2863178822240586087610772319755673951722379811552449177149572389001142387881424788012298772911990916674011495504949800431037235804937377727742304080279222298290553898062131770021482281770333883013494082615920254665318087068451990633492429975650433 (-187527586404064302381/50000000000000000000:ℚ) true))

private theorem packedTree42OK : packedTree42.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 577 37 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 912198206057106524946557473297731788091494209636200624507149257688151863254351100976719386036730206569320727729555661157997721039550457496164203354088815806953479722256791378802560416878358558309341542838597070014409397431062353647029142547235090 (-92826748346296091949/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1864190808967882784489684279425129654748272876459708858673657650072235504150184061326080629920608466429311710782023622067000798356673229018292038360747404547370641712608607214200550728570594506500320910936648801646867031032398080402536181492109441 (-936666054812896146843/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2687488675616499308962438424667100967918507282960616809849333623170214443600537219481577191694908838811707815515969016753168794995855063803229940558868964048077131005000206171107902395656695714391399229375565971414753521988651405496469283902124161 (-935831755526709947877/250000000000000000000:ℚ) true))

private theorem packedTree43OK : packedTree43.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree44 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree42 packedTree43

private theorem packedTree44OK : packedTree44.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree41 packedTree44

private theorem packedTree45OK : packedTree45.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree44OK⟩

private def packedTree46 : ClippedChartTree 577 37 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1813493009639030126250535703539210677198679147191598310735368779163865772562904974215127131321012261498814602463413624436079369846749472996819561940048046070868145288575100713141787151876596002518915910280496795181629140741848710373446839891153026 (-931457852816961967923/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2233685727159436439747946247504065008413838520538543086566105822116063607518057195936776772337662235650196852698670696640443313104183828164480840791849951302080852651721916053672732634149409672105609895005484354801854010584903543486155325115531394 (-1869318335448478356543/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2846749850508294071119927765665501429347393740031133627024299657075086164796893900977007447006229945800510130591226355826123816443516360163154838311048709119478517075224839714321372854308810553927172109723968971935554832240300468555815115937435778 (-234651781726776480177/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1452531482917954498769046932902019098817945873263090793355836256010157530515886464264381734354031140498151608953067951087880418388041749752265640539896296124243717527087505788795335394177362090347319298110777949328049271123225887375327678595145858 (-185500981251040082751/50000000000000000000:ℚ) true))

private theorem packedTree46OK : packedTree46.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 577 37 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 904519909296851223750202013048947990781465037353288124180861338616665507410957430759295312097490098885118115263311153246447199968049674405455363605000999554852925538768485556122999752755733789533912912415382842007363935050667224769633228799402113 (-926302981893806313681/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1509076740200471983466572856027224531212915647755325042104943951892013918325789429059703076594568260906581648551495436494736450116867760879149911550912568168853305325167355601306347229159202074384760168660901423006761456492651459511102549066203266 (-936246173231003006121/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2525878458218339818108379484612314056450368183245169346178817009089396226548081627070368081313989752986740938431899363025537261273661113650592603224002593728906256927433034851716080153310819656572405892493855332003356860324184600871743752014921858 (-93200938742433412971/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3046794112393602113455233007091991034942850043260459831741421909837147915039822888070314147664770621226169437074451152729675732937250761966478927852330223497969660142252989715626979056171398631822133839172339676568412717319368021119252240293978242 (-115476180923711002323/31250000000000000000:ℚ) true))

private theorem packedTree47OK : packedTree47.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree48 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree46 packedTree47

private theorem packedTree48OK : packedTree48.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree46OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 577 37 4 :=
  .split 1 true packedTree45 packedTree48

private theorem packedTree49OK : packedTree49.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 577 37 4 :=
  .split 2 false packedTree38 packedTree49

private theorem packedTree50OK : packedTree50.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree38OK,packedTree49OK⟩

private def packedTree51 : ClippedChartTree 577 37 4 :=
  .split 0 false packedTree23 packedTree50

private theorem packedTree51OK : packedTree51.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree50OK⟩

private def packedTree52 : ClippedChartTree 577 37 4 :=
  .split 1 false packedTree22 packedTree51

private theorem packedTree52OK : packedTree52.check model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 1766864652634088370862015362370583437067232524195359374022815553017968739739655938828570142222849751492743549147366499536856458529899474368145595302744758016580003932522013428650442960749563915725781951792911810754699424079395325661096183180271746 (-187339710944107262523/50000000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 577 37 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1766864652634088370862015362370583437067232524195359374022815553017968739739655938828570142222849751492743549147366499536856458529899474368145595302744758016715980397931234299136704784108358869856466736601587006619928050339163275058763683156353152 (-234174639352852443561/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2710787238983608976843244520086808783161249264287094198866297096162075223889610721858322253702568721944791541585849591220993324026835342691399106981366755281273792166568178369482546250704014154111570721576851931512277641176524292508001905159221377 (-936140351849926118391/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1296652762534962905337601602692676066984829187063805266497346161348362539867158277661647924016472192931284304362246513500723631171527454037227752266702831563314853943139710784813715875281395983062041280496273076410361909181368723616559189534253185 (-116653952996216862027/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2215476161151182833761743777820054199169315130244004292585877326604045639238818808102593820598010904554521051480612418455660101868824976641144230365996490085691713350195417990457098850785923073966566171818802547007793262350097806705032271434559617 (-232543956061405985001/62500000000000000000:ℚ) true))

private theorem packedTree54OK : packedTree54.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 3262813009387168560005192075008015637061871784003646440519057473926323012318406911035138980172747783893260806819097117322911810653853355050155005740470792495915867926241054484135869143935641388675230829595608645796171581287946826040907390250811671 (-187900048377943341531/50000000000000000000:ℚ) true)

private theorem packedTree55OK : packedTree55.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 577 37 4 :=
  .split 0 false packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 2614226471728369205123154647565003800306016486902772133883016335562296929278711318140575596121662194439162372063398420026502141910015272435796006253867486718234615005635657281565071655049432761878737696886493225599057857141716397741972993808957706 (-37641238762221994263/10000000000000000000:ℚ) true)

private theorem packedTree58OK : packedTree58.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree59 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 2332655601144799192680708912950372628517658437205460500128133127517220853528455468410740583074163021033152738380519780644146203287959529267816370801055296034897605528407725467242092750607975299238308499788919595694415531942497764759400477807169666 (-1879083175530021878271/500000000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 577 37 4 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2332655601144799192680708912950372628517658437205460500128133127517220853528455468410740583074163021033152738380519780644146203287959529267818390262684696067474723016702729478372375158523976827417154462625099069917402085718809059343113757598343296 (-1879083161765486765619/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2547632282273120034565462914079801218190354731602473873811986814695555298274278463967190175662644891209144060262049803458715983301074000257224675180331657990316440363630652433982072439136951908221241208165892432039412309367180045381284905780981889 (-29356137775734417/7812500000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2081797292475895879996153864531350645649209331122000349790378594272872102957874176710171082210773677327246774065205710097009240094464122506601551118164828780293208694537599208775646511201303023596938654723370014282087073818876095012290454671294593 (-922405977951362885859/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2225029602548303230339576666202035560165556541820455973328636683175512947703934925496558619728623053519483576229891336988042596467953960424410445307741298547015355923052743064128799714239678563352570454449426513425008156158227925704878980423262337 (-933328817182967596203/250000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 577 37 4 :=
  .split 0 false packedTree59 packedTree60

private theorem packedTree61OK : packedTree61.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 577 37 4 :=
  .split 2 true packedTree58 packedTree61

private theorem packedTree62OK : packedTree62.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 577 37 4 :=
  .split 2 false packedTree57 packedTree62

private theorem packedTree63OK : packedTree63.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree57OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 577 37 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1220407012892090371467134676854832110750089682402404356004651453152488603337427602351675643487826942907458245908135352684400908236371758304800543320281885157000908462786469425527451535293626306540108865151595695280412224290592232744437192304001290 (-376094932788013215897/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2127799481250500683076274378355637341308582135115153783038649215265374187311435178362303444765530781046152656350182114237213989793680564349522115759259568612815714394295180775511289221595948759876109859156912825262962516845229088889478590307430529 (-928920047399670577509/250000000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 577 37 4 :=
  .split 1 false packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree52 packedTree65

private theorem packedTree66OK : packedTree66.check model ((tailRatioRanges (1:ℚ)).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree65OK⟩

private def packedTree67 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 3086211194117905197508921773838919225217338613103001063263147059893317743089107560886379792648514452652913917355832969425141291417563228392140626372599690910902251494680595318543334872714926160058590965464124482590565195067033241552430548027572353 (-926912541739402766103/250000000000000000000:ℚ) true)

private theorem packedTree67OK : packedTree67.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 856728660993587268835713125552680418949580131175306374530623039003440436286913108241338107234044690898020942509917215865551667664128782654410483287964617195089048660452515916610716801898363237742773192408076657187261887907537332868020269722833026 (-235082815285818296199/62500000000000000000:ℚ) true)

private theorem packedTree68OK : packedTree68.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree69 : ClippedChartTree 577 37 4 :=
  .split 0 true
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1662964667571278066584974459244249901691480428516678727050825243327412541773387640284145977520223016593164044341395254729646741957451369132662915538428626352021657899264916033820884555569922611644975893356271084261842228819077241137255906603995266 (-58696190042208219171/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 818468636054977421816064299379596673499800974200309049607728802442947742543174031697726915011131549588107611661457355242180287525124469230668404867002193894924447150049167818254005944605208696799138833205431173101225089766395834777589018220417154 (-940379113360950346431/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1652568243287026160236982413119781311075358265655500844087680180229570193711505773294918872247519387818565629736180050420995427614492848506892171237003723225852846351815273021048842694873635875271298155775716153661610412657426710254096156791844994 (-231921502067372161923/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 824133687348199256137505791424160362975531210861409700236295794756306876558672746227287349285536326354954990757358810889351198775069654123339290519459834683927692284037341719615709038086590130762961763069265132571194917047442479746444329074204945 (-74483330225584653399/20000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 1889815649823331974475047172932687761361278092109572737895126967341855134027902977040095234459395387298609604459774940677543429703912838548640255764758231172647267666130755573869030577914651303738090598073377352391117026500639218229330630020911234 (-934661635426235428269/250000000000000000000:ℚ) true)

private theorem packedTree70OK : packedTree70.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree71 : ClippedChartTree 577 37 4 :=
  .split 1 true packedTree69 packedTree70

private theorem packedTree71OK : packedTree71.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree69OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 577 37 4 :=
  .split 1 false packedTree68 packedTree71

private theorem packedTree72OK : packedTree72.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree71OK⟩

private def packedTree73 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 1586392341502782171336413178769521771923665001848822278174356127444192266089596598318089490734058733753128368844157420263377033995484899805927416525471676198846933163694293713211052919457180509862976526295294403002130881002607531373892851083686018 (-92666617245229311663/25000000000000000000:ℚ) true)

private theorem packedTree73OK : packedTree73.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 577 37 4 :=
  .split 2 false packedTree72 packedTree73

private theorem packedTree74OK : packedTree74.check model ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree73OK⟩

private def packedTree75 : ClippedChartTree 577 37 4 :=
  .split 0 false packedTree67 packedTree74

private theorem packedTree75OK : packedTree75.check model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree67OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 577 37 4 :=
  .leaf (decodeClippedLeaf 16 1875587305182410144540740869462985665982439655399285934216166046621898120925164216712010549155432508769718080930526329418014666524888528496062800312916725191185160854204971911397558085580931425184909307017023230848102579058713632274845451201425538 (-465214054774801197627/125000000000000000000:ℚ) true)

private theorem packedTree76OK : packedTree76.check model (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 577 37 4 :=
  .split 0 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.check model ((tailRatioRanges (1:ℚ)).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 577 37 4 :=
  .split 1 true packedTree66 packedTree77

private theorem packedTree78OK : packedTree78.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree77OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree78 from rfl]
  exact packedTree78OK

private theorem numeric310Collision60S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision60S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision60S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 12000

private theorem exclude_collision310_60 (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 60).1 (representativePattern 60).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have h : representativePattern 60 = (![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,false],![true,false,false]]) := by decide +kernel
  have localChart := chart
  rw [h] at localChart
  have here : p≤(16/5 : ℝ) := hb
  have below : (31/10 : ℝ)≤p := ha
  apply physical310Collision60S0Grouped4Support16 p K below here X ?_ failure cut
  change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
    (((877/1250:ℚ):ℚ):ℝ) X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,false]]
  apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
  · norm_num [frame310K,affineFrameK]
  · norm_num [frame310Q,affineScalarQ]
  · simpa only [Rat.cast_div,Rat.cast_ofNat] using localChart


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal

theorem solution :
  (∀ (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : OrderedChart p (frame310K p) (3*frame310Q p) (877/1250) X
      (representativePattern 60).1 (representativePattern 60).2)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K),
False) :=
  @HlawkaSchatten.MiddlePrimal.exclude_collision310_60

#print axioms solution
