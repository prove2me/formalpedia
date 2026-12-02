-- Prove2me | solution 1 for Hlawka310.signed_cases_Tail330G0S3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T22:47:20.528332+00:00
-- url     : https://prove2.me/submissions/9bb2b115-aa11-4796-886c-304156315afd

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

private def gridExponents310SharedP99813D32000N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230827711256, 10230827711259), (10463337330153, 10463337330156), (10697515349250, 10697515349253),
  (10933348570306, 10933348570309), (11170824092740, 11170824092743), (11409929302690, 11409929302693), (11650651862615, 11650651862618),
  (11892979701428, 11892979701431), (12136901005103, 12136901005106), (12382404207744, 12382404207747), (12629477983082, 12629477983085),
  (12878111236368, 12878111236371), (13128293096648, 13128293096651), (13380012909391, 13380012909394), (13633260229453, 13633260229456),
  (13888024814355, 13888024814358), (14144296617860, 14144296617863), (14402065783826, 14402065783829), (14661322640332, 14661322640335),
  (14922057694048, 14922057694051), (15184261624843, 15184261624846), (15447925280621, 15447925280624), (15713039672369, 15713039672372),
  (15979595969398, 15979595969401), (16247585494788, 16247585494791), (16516999721008, 16516999721011), (16787830265704, 16787830265707),
  (17060068887656, 17060068887659), (17333707482895, 17333707482898), (17608738080954, 17608738080957), (17885152841273, 17885152841276),
  (18162944049734, 18162944049737), (18442104115318, 18442104115321), (18722625566892, 18722625566895), (19004501050110, 19004501050113),
  (19287723324418, 19287723324421), (19572285260177, 19572285260180), (19858179835873, 19858179835876), (20145400135437, 20145400135440),
  (20433939345646, 20433939345649), (20723790753621, 20723790753624), (21014947744400, 21014947744403), (21307403798604, 21307403798607),
  (21601152490169, 21601152490172), (21896187484157, 21896187484160), (22192502534640, 22192502534643), (22490091482647, 22490091482650),
  (22788948254182, 22788948254185), (23089066858300, 23089066858303), (23390441385243, 23390441385246), (23693066004642, 23693066004645),
  (23996934963759, 23996934963762), (24302042585802, 24302042585805), (24608383268270, 24608383268273), (24915951481367, 24915951481370),
  (25224741766449, 25224741766452), (25534748734522, 25534748734525), (25845967064789, 25845967064792), (26158391503226, 26158391503229),
  (26472016861213, 26472016861216), (26786838014197, 26786838014200), (27102849900392, 27102849900395), (27420047519518, 27420047519521),
  (27738425931573, 27738425931576)
]

private def supportGrid310SharedP99813D32000N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP99813D32000N64[i.val]!⟩

private theorem supportGridValid310SharedP99813D32000N64 : supportGrid310SharedP99813D32000N64.Valid (99813/67813:ℚ) (99813/67813:ℚ) := by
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

private def supportWords : Array ℕ := #[814044538388853889258505217076171149863419908298509562408291170127576935109515959459580823135844086985196586000184895358086237249746801254303350034719071700854432176819100746421942878712949968733162632565344788334918577577488558451212923784749543030136644950583088213062471703977460067657910604567969623381164378741244134839438745017070305964739027296017546373182654533493329600564143378668669115083126125232115315,
  456226922441249838447878224493299476415558193899913649535360887911984426955896899917773700644337794538929608599628158726881602047925707489577046755102208499372496019910083216176394692762841406886811370162845906462632074223554352509028148772978209409893707763940445386630834569437985047285304897458334164699692959627388971048373757787707521602126145243093011838443640764532851859983350973054870547364637599866572324,
  408509908467200248518402837808546527388179763379681022877099432264025969816047523187665974075984322619104008274373397141822941680103519363515983974500211012200111084654506446078349383237137506673085635634863265588101031226139435258750986303939053663506528699045282027128610274253836137437094174444537471049454546244696292233096108962478078391788041433184543334297514231893186677856219186795958935754604204472506087,
  938373167471603984691464581410329733704398194854271334524697031804902488045851479011309351579110692963505313817411761333007835621072820715018321701370810515264261751621045717118822161759077811271930227965965637690742087322841418633166641555301504447508527804750016109849952238752449849473818412928919322019545443973081166743789292748101607099988756323024543599790301844673549389763515642483501952649596060608982329,
  482125636659244807500924837236834810142608851906953042995602150074207391541891016993719311287833578503206891013653454829659548019729856074563157451408404586338959444467811822492948910220588876112169122416853438130071593164274566972759142994699195030869348129160789467965141474365913725988255417146252879938107033580222281825623492968803856462873350487770949542223553633428991840430163533157032522029818258834089780,
  1036556697712922945083637952749545476458292750579499032543317645332949383481575418260435634819696849829000495345847671555086356041017001298317216639800457275184551736487137426167703361853092335789188507194338879492785653612524541390255280536904626974133727656387783050594050447267024812327089777073556014146261787546270136575387014226045569121376105820481391074072574367755611282396203489831547000666365467363559134,
  762778403652109668132623872021423915942192206623510049714747747588279897703428951717196462208768118834146352738021939296036293069058707323062474387085488751493271958537542367876345671253690543167508618099644027535268485667026970255998885228559336372756325880141067893006186358190909917073147469992465559162770773716485952220547886700400865737932264210157040298359519065247551081722091270478747915634191641986554767,
  714618086716607494611225390891550233310678511287702668300459426669006711934565797378735652607470611901326485666321052641556976424403002423338831855327024819992113904605487249308407974682007917611232657818674635381935620981983094713969528385580871673048847201649538861564968471397101919586182643307529462371485782479596287254725433292007877311717376734237752416890767322778960007579148345777795108661534281768589815,
  543618973215138205722816915852407921126638275974291648666639700653538814056097253555368040389530535529877861635234593661088239494542566554721000861431844746283989514752505159932809963904475814299006894689049002862348821049004774169421003718682620537098786830172217648178337030801755732311216042642306334441369600172507727153621753211714367896874750044428816053242643191124098534313369823920119038760062295183808655,
  898473853597891954335400138523958278154827893986873973600791282460799698031940605366214050479323411068415213324287704401623205348753391423152708206862680572092802201126991963240765451207163270000939680230339823761088813209990160629799624293901488261156676387058206852479873965981934827705588136054537449920917926090538777706940171534802774738130951832377950809473892764498948496096041230732727036418385925204359124,
  690313500248268739829768509059833640939464914018914551379497163409654428802673384923639314849827023525325184198224694514398730768455320919045573084763724932464845583168209648508496565499767683244161404217238791522113544475022482563137649244171279398040862724928819692597929924257382865784084153253501176227372273606494726426678818364149927793248420026397622901277322323132630410166229413385392089981421022646051561,
  345411195670289962754002760745675566665301904879888996335248652627139403838017168027237356978070066730467482155692479474058979922749573627256839385284646231660980512020142798615339943178919923074524113493842286740583264777732244742389888992917383400123589069883790367400453920793571125633961225492483940148125648181507119473449472368499732873093207720856081719685563164323055475448354095470736294707484506018972993,
  1027641581837119769127440844606157898231616305068386781303947586830217122117413212295766166012231666338165949818590156633315559449927758540435301041510585367005065330184346314890268572999883940717417212010898038679431214732602147320157786514215386959188608322972337035854502680799843750880842659811562589200014768706083608255354635322285445907227953007185735214216507181538520749531295408285764744389327416714921174,
  395248525324364208770559415602142430468934013734667816092771026345413185129492591285440098546773310072127455521904453923130968115882104250545790104932161251280319302398260503401445755049261959552806327313879732412029752454179153965762635893431382089815119924428710802585151389434529834201382807071106636128538717785424568619311471132381682319765420507345275233865865694619960671593350467742624190426401048790838013,
  756829396908823200191005937585010926516554397460240464509388138644427553699934044978918944840174435590549472567905946097702588109260001169574419323816057930289388989946507300565520418776497038162960858902340735856335719868022097621165756630675244224930720687198336454893016936705759053523395265968861333373296834157266756950203616075025233629431588188213248295255905009518279903377151445990004158193547893839910086,
  909699261128415813799397072020082619210423800980485023937754703051551675259910788559556724680183693511507677196846320451607757851886794265615064284875132911871862278417812725610778736719211482719697643164674274213314403210696480499886212771250110663443568345852059639749386520464989303583833997673226851655215252247264143813572154359258490420075105681198270825597807019605100351593622741037276992613034269088391663,
  514921561810573821818845654825829277613991463660295110106952892526551305207664538628012945960650368666371454978411738769575653439459175846274102755557022995696265076753439866968191506902900288469978884727983119972461337703573825061856704356423609369354005509118011015535767950545617986438086136865306441905592348502235925142192286545129579996664108426581282673558519502145676187281766337877301566235309347591071902,
  700411124807780319404750286159556883542989965959917474665380103949613395665344584346095181728296507080507032514672812178305703086838518926815914154228568157237814942271102806100886941628335385063650893237157489224533930347507955174391520827208000985795161992352982904146964410964702150559827703073106863909337967302602763527382529848094355704491843719590718739091206948012600155351668901510677785272694675596340607,
  1097330729843910203123781290356653081389292762683681672444313160616092040540951166374049469515978524563119050978546959307138746640757347189859503195899160030350085685207468071738170780192630274522309009936959335935726152734846251076613378000620614432159689547873522173737952449917958025638975301210301432314545532589323064482779346794534048351331574327371701292856271850273632996074395566434802275062624793675245967,
  1030967064469466958869635836169029181858645419234216848661126170811094896463574420941640645261602374079090819351646259763538206508989431973747288895619326510215207285986478841356133006564715014789263823010853095879830213888327678186624932432452667999842782981787502952254684578095151587162549812062805224731218389045427742137758995683740115041416048148572772395599252488442658111512681650783992897924617378891625319,
  1173169330323290010933669001796363679461497925205179237047786582178657876455986431804739092251503175999694124336706196531791955237935454153130426270929038736849665900197891964140025956641836026794925133234243024372451042367185575934983451245924955091440019404817702209496121825964192977951487367014131438573792020107988236568536890796981860331549315566098132879419450517090318082583648039783974129702855928331844424,
  749243384218060027757148343163104230604917578203358121593576606949915895996261715031292693587372217582362981976263895979897183277867927151193000889325918719827967115361858882527133587412862376521660286104495920557890775815077685159039646167556741987116225864907873601040127968899162139500167178844488444142210162672350091679142768748565877141293243059579174648513055081764772304823758205388579220602213355695514187,
  874795450860035802802825084033689157104679312061913391639138119326034535677576532636215993644830449501691371167515078709409032008305081170159055141131872719459944777948508944944086018597085576164842839502481129448891942384299726537109024057328180041477584282921234719828363545801116454292266573021104850804473341997458594798113790216783065639270394603590619247606801167608290232433971679590702834113706103047188965,
  904439179257264842296913466917147609785311261628495591385257835854677748321126240407968237740394143267099653768598326063195220661008100365902179967548023565749056311385784617410047947433618528951021905089661038757432181553325570721846068077767359448148981252956442555368425273840926343662384513817791455835420843191484657154221238515567197755645211736673081373578552322227259996394285022949351370865445079649308531,
  634751127694998425309154885087070296441387963647164946461942384014650520381972041975299743926468754779414497760276119490740966383762242478852959747646156577576096988258345598938907074422992146538465450204015922428210235641423708211802733185347881537969597806165958400479042684759574743701201147902362745875352517223390390109479478042264986911790105184902881960169697163851013975607805423424739466899917202459326448,
  970806930224501038278420998882775353656056286723353764242901793768922731522835829310761476620718462668310631210703182070212453489878261500707255926956803005410217383537402467181271858800721643780287701577422983763633227837739079651458794947456679893413173845195335500839021959055813011337579438424000010554996108154387391400105110566185805914281306615259899565641504278787336360720863041181708434499986460642056803,
  664074416833113404210551870308132873684841235956432082495129202665009809961084420699282937477227771510707766924424137321388817316192239191513675128646993301773547246804512136438201895429375709122177376253523407975884937100336954437076640419188210899468174100883866609761713305168384805523007710586197005969756157090388012575821095727937170848965994324962266624415232420361046466342212311149866070351573270672833800,
  831909010047755888867066050057209455744053682312788103408129227165080988935481758304281916448854848482259641249428988314884044180371660588887994459474848206182412634566196733866556090771743650931566471131681781219584161901135652194711230806008161242710640019978478188504631320630998343529452464200908977809076731702032100606594206610607569658961297338926144623953997743502027381058332564327162763821736121500781043,
  925529511138363446469302248963284635946008982119385725685339561698668522913200345513451156969688133422603373607778288101816705090691316350907719714020836906046147693413059557937160874702980080703192614593632376238530696491780235022014219886643975317936984316225598503286198285514717183604750338053013130671970779618972701052797696745832811342143851098436392171704185192677496864579870108665171047581668044113576470,
  1116323558049547135749350606144172360497429247047217285992323020179871463546885579951933413131814392861717128680844542530463047912069715033084337906920871268607865198078053525669785964528360234837560323736599728429224556337758503035398932454967850311673280146244716765370347461071261190657116258474570745047801303969796531650472568884666712407378164186427668436266093196825065546275586724756596356998232034092390311,
  638509258814954484520837296781023406093023815414081467137676482458353556153209308847861780845704455082611119870047843966337027450457080461484363916217215363362598647552121193121882813017119387297266876572839709557645176218792275957209424375063853358461012895359079039586409894321864430329675612481705368051146797342703106187332655876928762054994732937289232686578539559747333478444948625785685062310256496639519145,
  626118299167511551784727131428281401800736339171816189573545905936066691467709716517243670832049743363913165536213292226455140994484482067068159694486733663695010711331502961018908585284080038257136593867313607570114245779143322459435843895299875129798732913871162465991840211601856231560270691313248935791648408915733886594585482636185447362990966153692286033244372506525260921561215388591302881634986039980675677,
  695752072209056116773115213261779659998618502356108169168246751997484277197677973560011881474972245862111148131398940300636536618055772947907799369366021381695938695127876018806470515966266424652246135209890077794333389316504523743422040218006962521234269842730447977080417228921206135797399526591797929281563350149614674393828035361108885494074324390710821052927867009674206291401153506734375194171066476145768914,
  1114128343054419662513094559296286372792805998358349310029171020010035876430648549300343586960684484369525793316374228888974053649688442345224342142239778925656548134667188478176120992541888412785187238816030851848668517108356982752691000958182281312850599847770449574976804149713100992331538235668009248580216036483010594997763851273811345281661921739664529281663972524389404252675830790917594492183908071758764086,
  724778070518346200100661809271152352731959994508800069767496434098768869103185842301907691550746160235554221613721816844071361162857689364511488426755046470566387358169913682876070660859478875864689208382487736076517041998724678923471364956475651902165231342325488567045678372728212029219720329801818105596906934511730668309774940746053287434511395406206438958564184316653237860851931704251440641459232912082577101,
  510212032635243267472226775711954747870223917216283901687154311298016920027248206421458268515268997369849043327789216748122281867118320136109862695596114315913709874742194518084985043991872438739301702277845304403928147186908810527560852470594338480477994195444028190841877269891904423069017161843450987108592221352720866967761109091518000303304753141759089134632231546372670045030570336874787054344496916407033121,
  1077930834166753007796162870150801074488745492896790113605025671055095064112376700953860352293603314455421897624841659594905646890981278071667545864144223384545029573483477067962574888521876173384835328406199451398952930428953127943445025070793088066453037736363099272256413293277194813387983110000974750961153093155347269913243702158328815522666973414515710246687130857784938725384094193589216304715694501489729977,
  456803060065881575819933881894750196175299383635076460396984971137159508914045272604875065201582678659205147608180028260740167882459859034130050901476008149378984561882593453891363904635344033166907352220988707081061626582059340155634068306868283291643442022143777093387937238611518524776696588802784525722327576499293387747104669300857412790062259632079917220636283128410394317437335471351994482014048677893377557,
  840782509039629068086370531864545370495296934868680910163052548822197054216211006172821212101228217695484138553691494636686661157417935512471009395843142827717425213470243619419024059506585530475129781299626631865579353709383934803415394963431701828949267886293913735777162530254991201539413389360773818969464704877476372773574078443818763898620852896261348452491435139775501232781924106267182005563251247016809135,
  1081399274472738457225905206449440864444902819191864846138095288876203195276773582241284670905047227015256612772746404873022617175485134727943310247483758643136463368016133014122019507338016361110105883870131619240009126917195976402858693892559567007212091150282474697119381320051800248588058050801052342395331267865688431646110954026562154136551065566641915365036348724182315704364119289107006840040487378780115722,
  353889927078040449474228805335006307752586795025566952866911476698042101924958476077549797769378588891836526156913301909387950092448078686493969609844204655130216710462366623793610616140405413959101050798281048309336557644840017575473618462253769312484439038675654541410066138674105722343468499342371251158216827599886220935971664394241451790954890369341202098168000835374318417467764014507056889149503171410704591,
  1044500381777517379776445283523066708223495005836442582365017154270181794857782258279778241112262556921179376146818262234725288260255627247940960297440214010781893149096426368819194947286621384844822860739568970787562678805720166409290012203175610500440251053384336622328329893045172950562277356219808724380378357026838177707097484798870183592861898854878242319842785169978306344620071817998073036728151072170123917,
  679014950176119528112319141786345759606870982818166105769337236399630467572223781210909535480070540073716659756542894282271628078830556994917405220845907005951846534733236488558074530323648809049486044494768622217839018445996074644998250864731665022726489711173073928249582715220818979973435809479039016464885811211008189768141782945245215623452122608640087283749729908252128858846189398567094999807626179270770781,
  899918595356721089167087188214776762713879121835358404715555894538235037524037246252674843052781774512906596412575139678201405396727460275208319563764422082763375784538697178380713328899879025715142582417106328369209420099674721610716675292876334220678659361233932984985948127010839863569957471277334704874294888481875399932254136475247075141610606831591870670444104518787274816332812124705584443616763367649421835,
  820382636163777086527166390374288466129199626843747643092427599378647810050109268394215350337661140258883674161616483334333253427868435373891313426536902356318926800555701465974675788581060176781074292466288234042578939670156782018532642550721334790676038758016502942740857398945128739762845537413648179825889212585841661274277561970603482788077460131284474567376210527154749677930528097554333895275072516038029560,
  1091538172120531081225279814363664877718622096150483008275633688490741724884504372482897603531752878392445980636903784518672316026477428441408356165147791884875113189285173739566729712187222981481959238322275079596741857092685193821232823293406186734187158297260672252906740266559971575410017974118653711630513449976213307419159468132934073313933750278998222951234335602775191629192014709906648431842604199757782680,
  1099031143535188886933581852340570432974691320751190545835252097052028046734865529976583659941709900385840255341669326855828640053807701211714394212432532717576783748306279343437029609536900836856704819859264520301271209760486447041751160255556881609861852255341626592612525828528077676751976876428809362139378616255118982425543540000041464976621408126753708777880131578441675350877381079152229938629718590416762899,
  1113708183679592485783086902211126060617664991584491694628682951050542306120293264205415326885524950832525066669030898092365165340197268653454248900161865816397174725147528150404804319685859471729502904794290115847275056241550045382452115752303309605030921747293639916618090332751058464587149584124867169112505794203759346182518486497283255019028667493853442377469943212029625449845968803319422161786795069751123854,
  1041419022347951139468750888800265869425361451580313089222218095650308767173335467125304053778994488563203598827943172694599066015613328670110058365706682109435728268038174349395356492459929528127078674114471306475470985862809217937584951583189698349842457483049268202385345818925830554035960386239661652340220121712105621863716757278309521803431662603336036757664491923491009146619966174699379191655116759864531038,
  873687699896447256295318936654148803584683334646323235361003824433766456764945568715500251270186791191034954670357211657293908886000223674615721055098058862813510835003715985066860216866255027449423132787707062913989657008745366698435289723041095360804519631179083130151933293312754483997893740832998095890880313696405322721218282572403295467454273904130098576833209100495317272927742449426036128198085981572245063,
  865562240928135529862844346430413758580915065826050113456752914749807357375997043825681615487416237379527725813878693910118148235014417214867993558690214640254494478414545664822832194069582407349698614453471935417901096459600608520512317414482916733460280746720509429969838332770393496517947331839941252751138202988898908357258729057349160271406415049186066688700089333674712257370786458919879719819189114631195203,
  470458639126002903268976162236861576638480698618146281631333686834480347075163076082462662735664813951186218623692734624512370678398092599349589207739264788056650294619707459391638940449107488834710140153947208164318690866384524217984049791008037330931768679935281137605652938300237175247957608175520457181198860612003536957535076027402969071953596148928075994472664150933479538436510115774006916348610306227074961,
  435450217414693881581751149170096499443187292175361211391582728826134146695564985593867445525797854777384747118134975401387743001389434728465882745009488832660856025329722042021072345986838510657100831762879090796263287519593326503942731944715476025407041612022387328528383213741393791418405644022234724259498280694709633657655767250687223301435323152324787912307076864813830105583334063714049119267104290308147569,
  774960715873948662621861909337485921695958857416054025621039680136565941520942308785779640338079159556412748072654692226023121143337340684044221539505879400497963678785813496752105468259822142638958560070182522947442858949995305113981531219944839683490220346382842361990809648886253477484001479271542613100064706323582334018750856461494085540656377994634359839705726760148418365239355199946171498919554240764388482,
  982521725599395286750701772850138970466331774442821401728300733937426753048293773215734391725758574581108002174196177322642912706754468894582226466670894289340060072327648409045456566340059107345941937545161003635652232770898291607959960474831185181512992229312133811894788743767650112998307700927245226495926204187693734295723051928390063881236009801591001379744383675961224668765620400497263774891806158977238561,
  869022399940684555119077581084469713468348523459872914339586370071588534841022699664283632022619821517999445914015115151501999155666723030367361071363173607994101692300840554854323917727735370152222920866553878233559154107790953748051196401567011093738972804813499126309752928588480802839224955486135374521964504495639521206150890588040669414931554290618452941614428217909582007850184044515050684372133095446060382,
  437172184003565326727216153928551045515553040998493590350411268184942705302118868779319671907965166967516858244040174009441835964440429776273200938918872943754343673811951720750087859648639475615347221731583816900185660746666711645172270645673724422345582553899931178338139020617953944551673858815243941828437318109763728688776050186097212544479033132895604828940114607765162311580496372057539777603803761291849441,
  710891720538762850727095099726913618633788502908557678960734119053969091306043641976284257546241366964411969421314521959502631462598000270697789366393166950180591261935624910725826458557709295951412513001310012972282324774838853196565615407622166869408533479499442633494906397315843188946331034482360921269031812453533072329462231705887453085985714412975887715270808560372180755117379913171215931125852331999060049,
  1097502318477759673391230160460306288410219536134173648693877626184364211390603176506098557859459492901680658477060275506842545795075707380365574377727750945253820334188569685309943217884643556451674792721981202196798302104477007411016309028052379276496911323090189956740793564282611481916085204403126255791512017332869184680969433462133085146579850064827895272149093973160780159270814821283888260719165945963312836,
  338525141958235960807322382233785303091702326273569981214081730298937877095088787594186472630293028260851276628182758360067409184068790942538084871230542158756090150775573044733314575278663528029397598736952064809762927998292883447861963029630076480790642397544313573079900791937384170307463164539213091081426562215876439810491497418722338756424117658229766602591599190753732210635846068841373446471568105878375467,
  13838592012427956798467714580384682765738972958874838037861063728808973935757962446713949855211001422220131609024336167851210792187696675441328368542359584469662574069872567207286348427136601516900945551367276733068783220708248247995098354890129853081015621632508428637351355669017538807625501557580947337255073539330526319605239171981948257105049046233645075474536009009992915391792300169]

private def model : ClippedChartReplay 64 975 29 4 where
  core := ⟨⟨(174800353073/154401700000:ℚ),(1850560013673/772008500000:ℚ),(877/1250:ℚ),(498807883083/2000000000000:ℚ),(108631733341/625000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP99813D32000N64 (by decide) (99813/67813:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1709053/100000000:ℚ),(1709053/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9727829114161/10000000000000:ℚ),(787243/6250000:ℚ),(846913/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000279/400000000000:ℚ),(715247/10000000:ℚ),(1709053/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9727829114161/10000000000000:ℚ),(3545847/50000000:ℚ),(787243/6250000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000279/400000000000:ℚ),(715247/10000000:ℚ),(715247/10000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1644241523083/2000000000000:ℚ),(21364159/50000000:ℚ),(3332803/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000279/400000000000:ℚ),(1709053/100000000:ℚ),(715247/10000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9727829114161/10000000000000:ℚ),(787243/6250000:ℚ),(3545847/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4373571981357/5000000000000:ℚ),(32209591/100000000:ℚ),(3332803/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1792333731937/2500000000000:ℚ),(10649409/20000000:ℚ),(5729259/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1644241523083/2000000000000:ℚ),(3332803/50000000:ℚ),(21364159/50000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(164424153047/200000000000:ℚ),(2954961/12500000:ℚ),(21364159/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1785842590059/2500000000000:ℚ),(15168449/50000000:ℚ),(40613771/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(5819340956049/10000000000000:ℚ),(12722661/25000000:ℚ),(1813187/5000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1644241523083/2000000000000:ℚ),(21364159/50000000:ℚ),(127/8000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(997529807653/1250000000000:ℚ),(8493919/20000000:ℚ),(366991/3125000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1657381677559/2500000000000:ℚ),(40613771/100000000:ℚ),(40613771/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003083/2000000000000:ℚ),(12470197/50000000:ℚ),(715247/10000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003083/2000000000000:ℚ),(715247/10000000:ℚ),(12470197/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1914303502559/2500000000000:ℚ),(15168449/50000000:ℚ),(15168449/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6302595663797/10000000000000:ℚ),(13299323/50000000:ℚ),(12722661/25000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6302595663797/10000000000000:ℚ),(12722661/25000000:ℚ),(13299323/50000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5224967313797/10000000000000:ℚ),(22964417/50000000:ℚ),(22964417/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4373571981357/5000000000000:ℚ),(32209591/100000000:ℚ),(127/8000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1433866983083/2000000000000:ℚ),(10649409/20000000:ℚ),(1356359/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1063099463903/1250000000000:ℚ),(639569/2000000:ℚ),(366991/3125000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6972162840107/10000000000000:ℚ),(52960739/100000000:ℚ),(126277/1250000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1785842590059/2500000000000:ℚ),(40613771/100000000:ℚ),(15168449/50000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5819340956049/10000000000000:ℚ),(1813187/5000000:ℚ),(12722661/25000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(133605665843/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133605665843/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133605665843/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩],![⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(1155879171207/10000000000000:ℚ),(1155879171207/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩],![⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(4083885164757/10000000000000:ℚ),(4083885164757/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(3/100:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 975 29 4 :=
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
  (.leaf (decodeClippedLeaf 16 3285020701221218216195070847305639130233683770625113192938473231520545596616451549263351023498554022667648409787763995243173408882331056778748122759530251697949787640898278172545999887889106443847236938346653215759757980530438964515788575589110016 (-2920955222064217668542771199/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279148681011263253006057427981898100839352570885608715986647034240496088908436176406537400361617468413548104233773716483105919027312921086165457366217240894415487978310892473214001826088022651006923882052635258512785042160513517001304737444892928 (-2915733940762340834699230479/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285036667990153466378445275268482593810568699098241500320481700338847672682389519464302271415654211598086867867677532602370073440885404442925414284120695485982635712075522138789738605838434381740935026432471639426615379365518728171575876291498240 (-2920969477987401596321744421/772008500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285004682358420473442811993302562341878433375504163593203751772115592872826192670198376403605616799829680484623651280619665954207683528514408876367830294644865630500964673910547839655243761605722738231094960416346512800097900574790723884224843904 (-2920941114534160002714130479/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279601741335660146690109291458815236102411940219895997185723623540979038202929872484041601879306692079759286901566995624000944555731746082452908335838255963014162553981825398549546592332155747631552852059437759453109029110282652222360308269814017 (-2916136862171576109841539759/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285003197683332171135234195865373760750183761959527432210049561313199512346557052520918139293943732552084986201872419458258603902913924644159720507453783378525339444144120628378495989361028218183187205949230813224890478268415110762470198167613568 (-2920939686973922313368803701/772008500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3272185242282689757432688951007420476944624278706685520262369272263879715388876609188320395509923698220679041009368386863135183915106564588598364355835729322129401694687180693201848395523105262054955381935596526011039973205384008005602266612601090 (-181846394624912130072413793/48250531250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3290942106413066528525328770639339036557764979539473161779688094806805340840655770548693623999108937878333573451272591946169090085626045705719965163117880431490117831906765100231981350380973649887497906136132647650373054800145916475019752030441730 (-2926220366278952985190458363/772008500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285866471130007893662029154424933849367517149939622740967504554290932859854410430275569781777130287162513808411129791889146930996290008026277132346273016685747019646780930078175439459132436551088646233281354279013060556404162795688065315501793410 (-1460853634537503175687403373/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279523574494593603827846249168306241058468426624960701177269701745538375142029885310164723779508285357789389788512810997162772370217165311966517230597088384481836562136056581297661393106689104633540821387038299183354410715725550450675164404068482 (-1458033689193424887296003373/386004250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280690893771249313896961072240129377562114127593514030030258035842255686411934754211794401456401018182021951513611132375208431741752214889793919385400916495016497235122600408308115532589730337093281273634148836562949539605944745080410101537411331 (-2917105263208628340811089759/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3275729995220912430116173560400169991309506168245703677237793106154543151103169167856447873063151481745431460185123937864018889370516870109026798573585594765514027740880827295153437753358726532805517123517486314737925607920594250406579213615337731 (-2912694188489664650238699039/772008500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3262266779189231656329973352267932422968555400537537696908302644506583027305493258289899261684517805426295536437222022425836687337003039782744273079991864104389892953962100289262889452406049081232699474559655922062803604108161135400462534199312514 (-2900723065270462815795853701/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3276232883325035454385460791734388539478606313176293048394149216005545072911668968979713495209625562135873258014198427390278385334959386073379956447036275745597818113529405139791469444544557360461812979277391231695497938463974859056302208504426626 (-2913141316865463551524603701/772008500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3290907073290362616068521553730583954833971241616537557988848376684716157138082488778224503990770334702204706682429215361052278114111727560763833689268587000593478215981455222092809641564962845046976931429459778505433350106028543029229406222651652 (-585237842377380543243388839/154401700000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3290874723001590261374377867567796990223758046584207525011673975787471301238646797968026194247234759327304819565294798319971605422934464901308074662203426328304487216963647345537961686048705725079210274328951728254974426016989203750137588430770436 (-292616047294917334117628187/77200850000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3252582556149660030927137406662817850547852467051945820433700052497182874402823596811894477155165197382381476616283375982690195007635448178639074269223884276535456125912799554652525859985675517810581198572944900199866237665563159446238106247409793 (-115684483529932393940487507/30880340000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261790328720457042740805763954263068918920065832836913266672781725096467637674343582630217137012216919751891888135825149217323137278809871634545895295423068880160115282950550867946447316878896494265446934769655363731291419647919088076084438208775 (-1450149702258691198095292923/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2576506269442577927883381315118066843129620549660929386753721702610567998264541215225591094475477660441181519257625089697847627742254029469278555912801543569506385973194109579391475231934001303703235343383264830352390830882337330510847059800723719 (-2925316109141227760667118767/772008500000000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3219821559363666215736271555977233002702666518626819186839129129885613787956647511109479344804460002235393041289469726239888983432147619221842567455102023853277305101263943279708334040768348745305111363177117017254892695732702079553116458137981058 (-572596366644962714639433909/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214381683792211367529900819970260700845372702293647082969622150661841520995653975987261249749099959472397130095743331991652267901164201662428253630139429462090932337409830320809372665819346059525855064482408919193990598091328283777753065656746113 (-285814491443926416609563187/77200850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3236384334182449361019747178724200977579751786758507576143786893024620018976108419746537919151154370029181843738998401905592807892024086904882476446216421536524499685804269506356855277399801207163140764674973259950139861982841386506306165806547073 (-287770903579118083472168187/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2317947888778788031405365171827887264376164919070083765080846817199676384393985899563652711062932351273840671251500248421134515061885772690593135486327329613828167107611235391720736053178570859090355645249988320696594907265279067287165950118756481 (-583922241249672468576573969/154401700000000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3281206987669581791184012188446768743183021550808773239040389103076510345913244746019618341270691595576396716701368227123845507011020563479646868822624889702035918603252525402784586515665382910419293319440567820861894782023736642572441137436528900 (-29175641629088431072108479/7720085000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3228831713866095192790710071978750873159107421910794847393796439496587052922057365042690709820753311210048246926746994642712876958691385717466810855500639087245736129029421343395451928906700899427513506556584411446155926752577314473612215601697028 (-574198685791790895391905213/154401700000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3283014280050205626725808301737778598115965255949511043888475733670440572178560722132590825486549065081424090034038840675380496967361950314801337374612061033874401310369559554210854866896445290236347544149562899652931056659560276166644510518354180 (-583834227994426243124700789/154401700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220717469615359236208052901872647963259174842732975111702944353038625441355694598229367668549323103434852028737476061965965232538512139581081749886108272574357012382962057615052609012631220189438014004178653764399250486962761646529526320874479745 (-2863778427663193176678942621/772008500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2661724587865900431823937974593814309266412603786736682901535721785925734088825487472726020732086446688043350309096911309825731371682354295473368163289385900321959333173291075412055789760649349803494819013046720799318651397646027786521977624269063 (-365852862328174477798517103/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3272655024737030595724943854802063201078871025313523783664445133484193242989824140961325923488709645710356883618642429592228833648352914008495504411044066953330175314151455203287489092524495087717151229839671366655446382324747778364808025222344833 (-363745000333323511070623539/96501062500000000000000000:ℚ) true)))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3102191090706301557241341504014770475991341892284448904059595248837823878527364618413897485262030202881450852098065640177520962768843094307850768337741091278468330744882271992345640471197552921556873121056985687354023388663420652885814771517739137 (-287710118365741448658953187/77200850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211635347441531711880517763416841027284521599258400999824061989381901164315838151961051896451508254664546639913791097136641546713128262562194746211544611126746293890205014793347314949962202136719387956009172563303677044055852382831644719238267009 (-571140568037368114149598839/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2232492855843098425520544816717445221709667482949388429553642366946353564426588488679357119750789833327843435379379059626931084943273860186425103429721266250935986240716222532022354241183799791467944383598603204332560513620368893450254111212654721 (-72947428717348142073106197/19300212500000000000000000:ℚ) true))))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3257024860296252539386697353403520553234359009108456724515699696483475001616455074184468704464676082254401710231953399188033968883639384334336937196796873965638728526023064763281020846794339491536893079223220235645858414013562651807557900249960708 (-289606206587774884622003187/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3177043433708153056059251352745090541584252174728840106242636930011035207966702487629284589144053833330326913423858497799500111859045857217275875195785220091213355095178082813188925674752483244969010935921521993021782567353682828570165311323705473 (-176559041491752705639586797/48250531250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3208648832336611137930724048988107351955939100193276430549342906644984490903893410769744390693706993498205276192533922166085012254892254229517654634003806553850820049330985563078738841195409052183421479254105113618562303542654880122728381265469569 (-570609472536676181282788839/154401700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3220116072016762313635998924837244400088804110237097845792860308885137510523845620484444298379658132986396191466431613858437302112077268571379317397995703079453232139377448500452030073132509526971224682376075694435508510869697468807912984156410116 (-1431621851398290184013753169/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2886499759921749965721335894125465537099450084002610033231036808300485531257421320618016250925044629665917722687510882928188294287394591908362705458576470455385421688469749825780617142682731626631981140627832059417730416882414963534478087230165252 (-1431955859908736544463131429/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3093996674000782725208565883901240561378131031214613496487934165935389715373896322110102914711400299408176231973471267578528348458102672411626511655770007693104550661789545435159929526401838482544484214162839713425800825174802985501564697108164737 (-2844271478802307195385671809/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3130018850783081810234585490176785515564101459563667548643956958555694161423589721651944093965682285960656793090019778516457289865821407661566058601713102135356551794609114533516865161580002947765385868958494790889114159227585189862458412581224577 (-1457344729439118565525730769/386004250000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3291677671755193558346544592455328476614678325550683966344435542876635769724817398550901141247649726990162809805285700701492789154221615741058923868353395121292635122090947871087308542618180486784597031237107956273440424184127194109788339298210053 (-117074976809827875585393507/30880340000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3207166188908687825272065847683931667697665332065694234571092466931175239803937400267430974797565186264154462891728117264321557442164116966754697790227023262413708919423217369684735804121249063167588214017911377328455953871720545036094768968470789 (-570345803702839610075188839/154401700000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291917173289218168203026280460889687281968465873030955523818507567186817217587962136087349669015665990794396895446551444294767304771936827214141465122538826465538176468456674146254624921359768834925357551902485929438969625708014733042518434353416 (-5716967669880175111091061/1507829101562500000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3196330092422767502070152961534685603117183958524986745352004407077168631990050184528983687011569179636881986137743827402292387246054190967930417349033979702569344308655355792317604792666148369770641936629764974259980801474861859561377002263580801 (-2905040076115324013390756559/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1350610022762650328337400140409776025540403605989754050273152737113530617038728232620517103412981210586795358898168876810263063352279561931118174578987524847446899756719610657030912745064342740803001535030594377579954990186506635759693682054127881 (-2926016361857514412724752023/772008500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2864209681643750613765865171307574569701606499514636324173117724849541211146501573313306434820363923834462736967618981231876402645120951674338368361829607851203685198853426207154575883645779619077656777245471525488847944542453485888261156415574277 (-584898571459429744663526517/154401700000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3243942528542118885581620473038142135804617901642083395165869516886727183333400067539510307872252079184180982087500684573987653148543558021348701782348734276362745507931359472253563079255913072289607506047355601365331786798203532082498821213491468 (-1442214790032766668724478169/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270578433132885272682752698360613967307535677573750600622602357013815606219320248687264364965081113430690906240222510081910523008073349814797241746070751746334229827816922167937188232513678655080916812552872944811436322683455228537749588648624397 (-727028410315365165848055879/193002125000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2696470855714627469725941217354025090054658510903248845750518008385472551770914502489924711139193001926254531715636447906503512368804478340030754599127833994223526819912962077219582957957873628386676177829760197750397663079045601904760088423444609 (-2900565686531930026173731289/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350337768886501767653645053663638744967883193805853588370552698904691284351930620872343185206437512976223492800722512138255924073114011346304200830092369987294680411285428523234873068542069588401643902290109332448006760299229615839512154147287169 (-720401464519478047350674313/193002125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1759096962805341586605559587959161809692989348618060220533091329979305347198519991349712544407389185714344419501556911246995887006937881907014836088495581134404708931228302171170994224042558420090907857505636153820082800952759173112402765527019797 (-730668594883233688103387967/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1333680767619372295099591617549481877966948286508783643321237358714543876125146743378140506080349426209007318723760874635485626700075260217840051922599250949921584084054104016457451579152280891073194472233175413347796264615432294708460728973512982 (-583625930451411371223964167/154401700000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3253005115517412643929254399723365517609461485108672802352477782726267403935038079071254410121373231487306841180313851279435028296635117136332238222840869370588322969661032070856929343789175369740161769979837862886323969949861178228339928824209680 (-1446243920377662930216637797/386004250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3045050687088718469653967239334475363719720226928023574781184412323564645462931852311706514231122882025395265668478405503906983853712000137077074292741001464977502982578979406740842466431322116854102667590338457362010276446147898332568982074187905 (-2855931116628565807219725183/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3083960192261249269509506549866477445514732856303644361979895435247913279304831417253021638267816304713415688375844191510269073798464750250734337866755906429293871103898332610696272225696951654049167344724004508926762121176691808922820725755764865 (-289957813412062748347108839/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758351983171606216954737411970266055088230476527663547184485607574339401231212752236937490518643101092532236321002401943388036728177873228002371351156422014236705748951512667317825373773704186435952141707532282353830433231000969479339434017534081 (-2896955980326060904593581307/772008500000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2622900282205908871923898977256119731517083494116071027835095689195014992425928825961744890723679494100550225249274895745291703771246616543599757037572128104259082765238983331708910902884492042995381111796148717740912694816789031271876280721707269 (-582604653202723006208878839/154401700000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3274184266125190380085172943374250777520697921867494420457885627052060107763502020490014104058561093746710650311801820197467367193479336102887036298153497610852723480552630526870078624895947465685318397995450681744728799256144333786102311517466885 (-2911319731000567907326968663/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110939864252347603775427452148210729193120993370869218214445189565792582635373871559278642983681279505440375993619677928161666091251750329426661749799426332450390277368198310910460862457848733600585285320107249208031815797311362095001912503255319 (-721925059950268066110053973/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1988912268176781545306807213384569140883060136797824171208099575934631486575518146921366443227952446555882746417865367596029184481730706332496318742141206653028679054682737928339079566574495965801313969083419962438655945482919456637311422460305538 (-1451784613263408567184142901/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2304177813848537959082825999767805596309304311742505700506489418374956502420063199994560736654294543577251341961363891707279705029641056338112143117880555633655608857950929471846745155900833097450017911930353543373632089934604441807468832539291919 (-729045763460360041435339851/193002125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3281371317759647933408921066986945001523401161976629542385779854982913082947881428502876954125768006624443188194427327752808856999473217111101845369765497440750031189798861841745432483334794650224623892867683059110718100403144830857851386266226949 (-2917710281814484714992236223/772008500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3271100569919296980891809557397012233064067255601746098033034599448588999306817175983877908400485220344777519190028471199433039156951021729535858190943462874956806800910840043430530450607244438663119068222391371553453581124246142564319232878940432 (-1454288888530630020233292087/386004250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2471777653351826033457654241316238714051147747231557688237552150564021680266753038413490443640554726692021696003009147030796398971390486623536392317394736145865464471593754065837371451892147859465130529154983089470041700483842851681548318123675916 (-729788423368646912602079313/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1873267383145326627043282754750236558860359235634272173861788619974843028495079714124735587864483612216323481672454182440290898898700457436067751721354721095563283174838692930590437712466605696647233315996289827525774890013984037890577086539993357 (-2925747323827068509873256753/772008500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3206036637682530962449931263943172502941030471680121017244959311053432391564407498351031079549689663794883175815876458166413032588031465943806039207597010532769849474525911123603756576401459026689624604266160753573261770791596941970042496970354960 (-2850724631285458614143589783/772008500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179870802062351461292913372087421622100248924064464396861276114169164300927819907954309546295809294956712518443078684586148138867665217912520382456040941101700366714837964943355619706625935164056784025047899699038021916637469996542530392106373249 (-565491731030013894834988839/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3165374330309819650638205804115765898216635048700878906753445192649735589906273159029553643706581812134211943044569481084002800242369809067644011615723021898603371209204735249797029494061076666439840485149640999551683087956777267833635474711806081 (-726919691903942316560526327/193002125000000000000000000:ℚ) true)))))))
  (.split 0 true
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3267441262576871887284547787484889148442341349210440137753639772235033209572160535050639928889557748681785432987070012263598972761920831867491570498925851248818182810034803163589081702426964472568482459648120125576186250159778207793967072086986883 (-290532405436380771818318187/77200850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265816689419867112858002487173010267131975289533585954914459768433647213047743867899733965572572163109481275671552859776156321385251203543957073266789395002744528643444716739798315115658344989662055919516370991250897774384931479941486714345480323 (-2903879531862747454254779037/772008500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251226344526647399084979734957244069739121442503977636664920179379425075721055110248800610008047018468048346874982215904328391935457025540805996441811786482058717530360645987018304492763183949509089310523001485128855638496391834582762208888938627 (-2890906128057461265604850079/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2663756873639771613036106107480810053054279146348959558566847278065185008439143648706832000209380475941859283355653440603400922038326216803058059722466454278005952575076848129502757904955214238749552263032355131409321724937989343031283177636086042 (-36270981621888415398650181/9650106250000000000000000:ℚ) true)))))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2494688117441396893390392652965120897412607195944902563433586154709858496494402740910835698483171937952207162123024510830445207966523972830375569340724585938424735518388279509784158567151094454156031493693930303676357177020110648075205454449447191 (-2927106741335505261043051317/772008500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1938138542042961459030238446560751120297176040215514294665914762453860872215023775026934204468324007390574128502611956450251773617053113911492431874551434145301289480588202349310137661097498876536693539623188551514267085361971790865528894414520451 (-1451281016018561678284618071/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1150975140497816912794882046081275943574930618459687474713176045507555711703684963442093946122294120727806806831577140748269884938712459814617948656787067564718234075854686982152337560111408207956479380512818726594930618698707622629189979438420248 (-579929952915180563792018241/154401700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2813900502531064353591925312812995331806461214505711282682483199969731460688055341557101148891511250607913049788228963643807429000181937986987716341991773186487272399356215952341069647766283463674715722042150454196056126929784386956841823172526211 (-144631095093440147714261499/38600425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1902476724556282298691679122221705569721963334886641579336758908386607698195458517055264084910489109737553892997462374927176951244625301418136033149270647930569278343294291388132084789610583769426301542771892753545872884595422789233184054998532375 (-2911411628273852514878943783/772008500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1813797498266844060953678726749803751085472781370365529860423123185377658906556182439717714978932045921833765753439769172544842636827532709678054037345198736939530034170849156660793686188440015706681201505935633742108248937784874827226877758599448 (-2910173102020628071327595277/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1048072231968173519427886732375800954795142752413750039339697311928418923631645449799870487620785826685262685876436227687665086056987045294311894491886445228110906373390476029403821738834354437504180650381607359820423355533214682065315569462710552 (-581319075801152202410278473/154401700000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2859869351233504685201827175913146552614467421574259759760098426865806876318844854951752084762911301962226117034648529425640061729494930313604773126444136766473531165922490609620922658563407366527078846334774430360524335688297772490316594908086553 (-731810590166839438731219819/193002125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1955583943178434407978112876253281520216580495002478726951414151043164285113463347932367486783542798164465120425125352061653974296511678955581645880039155158239583310827370403492126138632258981930736160603374935186770004539690053133478899726237977 (-292434238910047577983264713/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2029940639123085847782593769374947761556471928787807419968633314079233694328009747410912442812389653616633275322924087134911445224107515896300011081064853923512341351911445283517482113549273090960845412869399841434097459064940905257714946863644953 (-731853391969187942040731589/193002125000000000000000000:ℚ) true))))
  (.split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2133577289709660033643776014738079613224264249940692624026784518185790766462895064391373260693588987056015976872828295991383570169470456977749978879501595317641598151944754724543144495870164500970545240732628236591951936244365253679967167202099482 (-1459973782156799426363653323/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1740639482104228078464945667724273572394278664437609182725371451566863266849468230083992039128230629076504741816374340525136452715891591927446051730668861055148809820990901593723585744894796915675937751038074202497871883238644600618080075489505562 (-2927067423227251558315864899/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 852034795583741693090953419853304833203557195105542412785156334715091443819741617694957290837139571613034880572386207949718718966024745682372077369785138852979027362243627421600890519927018765761323253781629625009771519769816287751650998697599258 (-1460049797699231006562637491/386004250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3018629669681824073301223313971520217692134632607781917419550141530934793644472922300229292011518496732144052619446499858133713716498944862414970276232958505495099931645461177275001333387471687897965591291859773261237266710510101401092103314968837 (-1451775205604687870029431429/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2755647478192719832875893290250997394793677555408603397798475339739914104140858876156375771470610521106210686357238465597255928337457521792860113384672005594312519335474673894856859777867765142059219455531324969380251877102147358597993757099004165 (-2927412740402772095871220953/772008500000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2359299059345664480647790632290452643181461047654692928161812188837976202398416249156470272705054078015582570639592938047192264918396995509920268923056662517455224982296247114696928478616023777174551732988558910018981267619611248807131008025129091 (-1463971599398064930954259689/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1852250504920036317928271229798327749285947994525232931056461999463948936437703903836409594432523417458435229847514201556381039641691185071205298829437442388707684161338724492529267595999469004427447630148899835037788877635384671974240377410523406 (-2860629730750366418769599307/772008500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2360734115029959771989404550143014820085013502659654391172554608766685613532421780702123802033812111890777394785596544064342969287116842879617803806822634162576265556714420634735461018446780758142630415132075390590750709351212079306004450506805529 (-4635044223627978852610167/1235213600000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1865010349616773890601773513652796260827767899089693558472652187447061085032939107081493694238549300978616146924606815810023959591922743565859105452213814811898127412172165375796733342897466028837298384308136378850357966612218760546802714070323482 (-1452781764472941609699315069/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1406957714070662589534532773953456293717757197000910499990342924178543947976545723984485410067732306460166773494980102898797202243886103482380944464247061379400334394602027431928761450056357925219882333203898961520699520793982718798747629159711002 (-365651311671996359927309973/96501062500000000000000000:ℚ) true)))))))
  (.split 2 true
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3256899939213361591611675475347953482570661132672397821022130031352547063897578833947146171751167951510229749712342429404927009424625291535629499992565880350125310525038521222678235969444426074137613007857714931884516554794057036148964035017404547 (-289595095152796792318468839/77200850000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3272191675874739559218370848899640375309994889451696171379503080361344262459273537011598578323363878944726677464638078996143198841798497634984736640467345310329949254775409070788670237261684977685124563915893868284295776526695858224646119872295183 (-1454773981957625473463494887/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214587636878620521907328127451021525669964137793084001201216614657819986982919617410302288303785699064806722419903213667968515309025570815382406693242436654932894176394173394450877372008475399376818870652621614211746211827165213744549492315791631 (-584705834656435479057662703/154401700000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3261650248323504321688195077571061500761553197436116619608085118494044212848839946030917585098559584444767781975059436602906121694416349033011964890690650957233400285763405519590896971692751733408993412444719510965304596528158635991603928195592456 (-1450087406924929153109404353/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3285849175967571913497797744755001853142807740630609467589325374737030171166065478660430724416738055845889483179147480263481959250614599630710817296927643260063726369531320660998345071323696626914069923937328152029526352679713001100098057351831816 (-146084594594083900085139369/38600425000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2497585109243169653808415674651667947047647007579669953698368747285752211135937976593328314856499095941118439851831035966287580296812041867567213877153816405502828605141856874711744094725574615716504791887934096024018598728084736575203512538358024 (-2919842538464751114110438697/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1849929488911835451073026619507479193476548712681972209844848332873199673126075328221371150644848861193697686639818477915031496404458156055698422345006592422274232712464516589562721732626449215384600838779974160545732811494005698644461927219327106 (-2918338727160918519309565617/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949004879016211642313061312118385640942976872554630847205693390041344952781535944404140080804681358537438770321269624609525583166708149277974357000825492475159816846228540897865226851548539124230570205842630069529389620249742709306530408153157913 (-1457844899598408090482963283/386004250000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1816047301964656760700911508408993773776705732282023751733134102299528579490556225410371588924247440780940962289431903498437861345260697078585500574932051098024125410223402289547319622078394866746546807137841818113471198707934091766230133900267785 (-584863515417882407488408443/154401700000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2100717991804643494893567489641558462840790762602508248211508377440823383812268918680967619556939790712584121400688892894883482049048631089261689529531914713307181265171781004014677824233548072731522314090005715815690183066629700025197290799186185 (-365364134670809157892787541/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1559570956713670173659599388626896464683441856624478338215646905495694405246794391708108682414343581703719054455273560195044136190669911883286518000788990980438239188166857027617297699811486478780238755399295177202686552329026199841945289449328905 (-731010360196967890422307077/193002125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1990056561966099061619295471261113114009045662533385634866033831195870240735111356595197325816568898095971867704482070154959535727392071274846283928712096010766320071159358965004052600168400232750891905559939414057288099786301628078752265891737865 (-2916410491761350115480491349/772008500000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2568771086184192151764672548029622382114247174838427291110108403123815760446852496278447825015773605601943887455997334481987561160152837957349996669384306528064067475108649083058384899504836438268501028732343599710510356874570154921051500901929221 (-1463902670489873921533984689/386004250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3115767923452655103306140956348933374967818244149270381545913852126976915242788868363967636309899736862913620095963273085959529074600219824500743650768066258987118339705814306829582986336655083108254234730779735606049263032936759060305676252967041 (-718539727253954058779369379/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222434338399618747160665408343662168381214975511079955812548009517089406587768406376580032020576687379448950780752903765343992675813079798771464151197310404813278869293253058505399728884720529062466371673010625183765269544636395159917418684518530 (-730087489392718454330465781/193002125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2305287230796739927160049869913552407872677289986246892082777597722232896673275715001244465241822758506512913768082824859204886898125019265639337193791115971424130647969855832664524837734242312730424021923141905583413913579365788582581159961239683 (-362611681269801434855362647/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1612994853927521118635007476237278833373043546755863276255001960195944157894487715873517276640809886540400403926689161509036777316730643756500660837302175942646757267812603233399235953212278129908385502790192057570624007304669132559448685561368706 (-2920068192328118404908119079/772008500000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2518015228245297208013237724637868065120797567065729058063983815381903348974974570126794392325867846806872077280680774049188768160300511654223889385429865078314320748900189124357229616345066553509373311758581393188093891955881771432815546009370905 (-23606434023163054720320399/6225875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1920809466503024583662350020019969741491081210035358796095692108674831344097578326949749828302362625438647692942185312034445936592520717608356874951565374593168584745640846197458130836435186905381989404341879246998454356191862571065370543413567770 (-1462262773550933161365136317/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1398378558141752155585118573684889060867445388073934943079822769604025110034210980846236241103298368706243150472154502874885989265514610685488039100834872119931977626234412792001571751757575191022861512815753566688356827529309517067008052080111898 (-2921326499689277432176843803/772008500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1717947760144373499358779947609374187132454213250754478894825209956124552427759670050300594358178058184370882563274985974731219434196008107208857118821037924403139778341382805541147262418559619625443022961023462961232429256634630532090368169709829 (-182985418834392472739177907/48250531250000000000000000:ℚ) true))))))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3156620764128399374618056547340489269544823965449723745983085638209729946787859682081471979389113231713696254365365205644638900585875174533019541645720826017850390643665675639719865174607141896792447381978591841405394624158385571464857684875297043 (-729213346586717545121701149/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2127141718092401438538804621427951063196800311771941888074429866871476516948219353255080469805904875008190902187125085159964652940098427017991581745466971638442460022246564884000682834270413122864829330022009697619828934761582000199930445861843073 (-1447757491007061545035105803/386004250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3281601286116788156597880338312927387388014631013664810561278972016982693721590204560768756321859219410016131056812862282862488967170729377104299669825433518257968083148436321908977613528487643681857666205019884179520208975049939608965758343614593 (-2917914747572299850180268663/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2368750162349399294181840961804455501185554196523892187192252848273362440416648651217626307632830865884386943867300667175451487100368438448999844669924331921686550233471475648686526853081375034570619746728902299530987085632211814322403952166867219 (-2911218746510037478455775011/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1997720220350919666442406749870710309343194272260134101455138543671329037927155722709483776100603337685698365792540702518567076961096541598477658004088128692607635056788575659397266849391509280390166538486110253787276563034688670457606244989235329 (-180509722223685574264050651/48250531250000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1957323800053719459980847814079988604762238431514802889403761846296018719400810074780116642835879956471846632103986243114551847376295883186826651219544553414362806221071929846417644685467738680314686540967166408208239887282157950008149880700813589 (-582584696993508346432387311/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1413372187673504273855395708697032248572004774857261784093378473233891441442559386018390363850092716077526855278080942110184296442634427084946990599336087521201327928378219671555035320958291251724747296848622681371379228539122479974169010831352086 (-582528342030179681376689343/154401700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3259183968579005555147223363990269865848787881812501882654590551208424626785275963542303934501242005228346934421075944756397428542990465399501931972705528059837430045506894864298090681584120079462829051533234028386247874228134670206796411473109269 (-2897981820032578180975517313/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1707958058693595709536636535618416885191518569181988525445017949718876542549778593773601421244432031827099921368401830319094267070064574357888179678670022043270271238812607845081106277087499229170444547466083983623945507478673449777601931972825365 (-582422411569398548643078783/154401700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2782116448000281747762381981359568351247383365610631027906180022951226216694462246023586069355315479940543437633210521502245160167639337180185247622290533645558277480010544871327303843091493786201522830329520497629780100552762416355795318112571670 (-94003403765245840938860379/24903500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1082807924762760659119309961494660746623283582510625218506166262200386572049856543580123051673373098723443444128129550860193050917289366187103478307594353207430393402939874454565506122516328757460875540191080050334672589743496555278207967471755542 (-2912296438660713393848397009/772008500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2357540813336826257561606575492486067090180698914572865069291244164214480522960572289779991642452317154467461272568381591375747018865461235747839355773828979104475910622202815632745104142332644794053245657655390314548987498557274474689898050175251 (-1457850954426137289005734743/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1469917288674433905762219477365061497701356534570810068345030993093212568274955793915182002685345706401314782269752318320875193602601650963005210746004746818903427213217696697136136116616809972845179866936490362712706702560978599707350850116145427 (-1458896249552588709485726577/386004250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2641479975109049458422111006422387878082113223278693396858369570846236273364001130139983571604710873076534107779787870916533455198022299582044467500985790570354123334205270559345628566624455605214054467468029137199224489135699639005039339206631699 (-9078972149604686581599087/2412526562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486768272788919112044579689785669810356927435064253235361210541889522552930029611771644496926811482463241595120625528450662160365786569880454037780181636078133083344782069536705421562661910724614104569483883048977061063484630603332674361464766739 (-2913380607464459005546926201/772008500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1027926493362835053946290780403739842734697906839686101483522947369202549911042592074163839689965384586437210061140473857678957132274960693695623950920016474471142564327779354483482774303428690641381555090137843127536076319829513176855845494907010 (-116257173781507813439560149/30880340000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2057254415102975878844788923391194540810060759100939309221812301468378610367413160459139759840546800507027515056715439606242554179213320154348436650598724302321016630591534948547911002185931140559606855359865148818777165011274211680779567291466003 (-365385497605447889358476919/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1444900174821905826616559237720862599937957731811103018616907008083576592843496210604104256545010895072867462693872293157702179273974065926117552807740316889659826642509239890237211944558748929285056772501561122783800940657576947536873276697674003 (-2921589898803338620680194163/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 937077661877298912136979024020805454086863171374291894647653840888296024945901306238116117733612518877677116469275324017653950491842892137020321252768927287582069222360810596901239837202821211984038597070884677317324690165278518682641829950496897 (-36507469712990476067304531/9650106250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1372618716040968354911169319992180834938810932984431492491553599046073468415322646990705089850448285319200821558396156385626585248930457002160950670327411042304640265338760298662139275731308866058885395576185704148210807922208001736389860981489941 (-182203343998357234313919153/48250531250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1252457579624737876718299973474066565558404206260225217994159056680811511500370453590733105450838532280601674035873985478330857783379455436573499106718920004520285206758381503429288248165793068170493434566318730455999392490258447332884501180301589 (-2906327254065931987167867651/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1318980947473569038123041519346210900223388025892035251333067105211900682531705324071689273919408611696709213883134228536158432028507237384616916137566466560819132303320720322340894082860471350063281467087644349938579787123048915788476856219275541 (-1455275338821696272094077079/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 792262453738092798632133379427945193362110395010567980207345343182803444611777615310595270605848281614726640360485970095354974693017276006249250363152173463244443120412623927558010172369020612735150161746695891805581266523737083372355659560321302 (-182039229629738925016543581/48250531250000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1565035707104591934985055667810846606450238203336066807151701523603970168491460240834352712632269928915010536476096370698970738002343882507416564853593604812582070248925550411257644448687208675429267734205047808774945529228570516739034865998463253 (-2926577353589085928801681179/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1378699554499784427441518646326550275266709264696938040336610186596084819412908696739228182060247372145886751553597682062831656950021820603983324278388097313989203420177294217309869450346062522108532381411410641335603093274610684575428905415352597 (-365048006587915156240291299/96501062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1048018158538631747038563961497533178803987829516769624997700001913362918907219439134143653746912808596977192699766834776898114367130038809787002750023698914942816829336614091088074524341428770257132836967438920933543826970428876502219676092731669 (-583835423406346597491073449/154401700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 899134992750604407576341927573877854623483404770841108842987330811228976733965492210199729363883199596377393075953005904408269534090785165205930856999908222953904922229259645924872703637520851021773754277055998628518189297581435692252552123920662 (-1461584343314403203563047237/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 430401812992764708612836795111333817805767298957300282837057015902940736877649801804858178238649147339041048972390681834000898553199217638856433159988429988286088247218308590310980603140793586958298557450648586644672910353165105296711285823172886 (-580034774991418410204813933/154401700000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2860325302767284863053017712385710107767947957659992548345118336864354718626011982510261313620253657433030193806082768693872313591183570743818222632071022849520178136513178273058129799855409085965643636974352786991485205584368322033996365435908379 (-2921864903117498390077822659/772008500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2831446496915520968799984187521288013147487723660827072716660879908365181711653775457102759057931922725589287244264112315375082173953647006375516419037237577915664084542049375500311555649185975048976002395359019708162017765279191002509092373025043 (-2914419396891700492169108271/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2381349063057148845973720925724146731780543964071682217813980285419021916793379786562767305899050489931857295610730709966714744736048666308380793530638415346451693928347451595217071321626333969996904843936650646727718580017276772348808825071100181 (-581588482876168083782828109/154401700000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2505907520569482410001184812111770037384376039957566041368972424070077235819018033256404666393391375917754875662317338235929591019237745930616070163827196005164254076626939675657735561626147027758209254391675177238208762181082486472852747853807746 (-28921734641811199005663/7720085000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2568969511707433121766840397168624935763330075437631221408772704839828511515401723694021930065359391312906544672640309219243151356281439778116190284531941802578043456391561126759922691368901269630614260390229137876479402308650038494467796518740097 (-2894178675823298129481912219/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2377687255209311479594380347900901929638452119645904299594560320614290161710275264779479526994171259341729757983857568749887910611963136771374358164015607975544519225712712860551922165465135991357905523716557545550664435065476171361930682788131094 (-29180780247642177552891/7720085000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1998323519375507164438405992532466216012756276041457595644805218138933317741197834043678699130232740198762584098947556177615257563052796500873628364987681729150387313300926790780579623743076653207641173243971030130494782453062400815286510972350739 (-2925069623090591254172700063/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1391593332517669485129661461506086105033127668036573112253230094904546955560266819041318905375202616465314770019105921477584634502503278924600498158187887321113867255506322684031362785739713286244502594803462164748153426353241033161640435674103938 (-1433724647317665917215031511/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1510682559566883800316249885731653907707147487061773757470717130854277070431634757047678398999484280153003936970608980155623780160911653361738266495330743461330320269101519957526312688685624863824778430352118143976903703321529696653532714170028301 (-581096019606490139270534121/154401700000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2088305691313289131361561883970704422983620450608528620203835778395191725013944439549858492774654732490552213517550965383411818284832379232925627768261742722176634863323194427073432198659411684612232636699452434501197410330837540150372176007119123 (-182055858996209450106853377/48250531250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1916291834630885328392292755418176021464105121580361377721519121706468818276357334834427259433445783443492728689914085048610662645182783385100976943050899789972101468989553594015347731284053946651449950896378995740104745520885378043212915104350483 (-729014354174861819340813969/193002125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1449033822831663781869395337582024004866728152786604962363054765055585603249258316679240511489613034517510795901632135103437128594800751034042110480013125326118391204993748133050592098386511258320849169891235117223115476522352136170924529694896257 (-582896932766887653105564051/154401700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1449534861603659361404078646323109453747090127068029206847154963439154392574111346593642074384784694092574393606057858525140742960063801267282838961422069921298457318720219708838426286187296309035025240928822927021502252060750548654798090095292693 (-365604516325328841365226093/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486692189702363014502547849753269317112636296784317368820459566420840997843057472217078448049901085402359827360531849204137702530130618856695992377474685246192043529173881699954454359644240778369251031968265791086280714444939997298549789050626325 (-1419890270418823414897659/376957275390625000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1087772782446667183186328640008770385760695493256985047069333963814398054708276597744366907757803082350238946212861489575706710735843563286779908839144499252661743619716103850905416777069129760240862212411587015284166781608133241681258374709219606 (-2926834584903223293878978139/772008500000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3041177013501048697255319040211224966196451578766166765898479289940300001982956231796472753296925430424139752520786139831157379424004023743294765597804299298142854030488804264243069469930853295897748855646703487569890805027915760711095232731308161 (-2900492447596969382938668663/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2692655006314617604575985233885960244861391578001118917812986302157179540115636118187919740249940700189852871799418849108454127151689425794352712652618883639896907649257955144069411092478237865956764222161033416821869177683481382033811883927114003 (-180654299679101253626953929/48250531250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2176005266466652788631251053458878463052672721394354032539856901884832313203303019721481662740893390611524406077498838681810472345021179392056479392094174198762694217297056349238148991876407423408017181401145713993704724851449674475306543908565121 (-717212264134350214644935163/193002125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2365666309861917929823197086155119075293789056429806111267932885219281119625269031932760298675609433146195985717203505585678236458365753024296189222924867674830974193648792772906440975988704524818581130246862613727533760851027426789634533727768844 (-2915817232837989557013868479/772008500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2663395785030072697269405731470610040403079183745171733229256585684903847165184122741868352823684337959625120640502507418505223157104919217317501776107448418027206306469064325005624220492823473795477276837542815434768726309592605108868888185020545 (-2896240505410540963465836639/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516934812881100818944258341297028517942981744378894466195469143343298473090734459450328434365616478010142695469250712432159813263826400156634047275532860581396618355388529757682793450807496827445943821282794148193573479384934254944548377199759637 (-45501676866371719343860233/12062632812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2174599227063913680346316801417664980419487588603611845627193697981924905190694439082725376559317017046197428040843909013881113727896654380375864190254399659009272057763849259295568675244205925055888186427052832043285928225566762999172033563033729 (-2905728702726018430752722133/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 541844286115623010996054398087349057690249293053527576589156026149777086718637363339456290113860837293683317176774262144215897983466062446387501084466579138745749804262004101456345086326083054563593877285770960265011580984551379949187246874677526 (-58131011177825521236723/15440170000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2171033923096833388128444818943163718553337775683419730646981408929507040952604710931215402100152924890277381531601689982562250797865301593524586635668971118954878022704898469901046633743431028578417754150422035712999493842555472126556887969501313 (-45602898792788377795721853/12062632812500000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2515846951442699224375432237201989158434674883690284873468644124668411036133716279769367965047650916969044568179354760319865748190042011819712314456024737151986604838728897997827176918910548255777986808638164858377801739331357251418034956464791681 (-2891144354656428332461056171/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2359869982034548843109189911857128518695018606468099676022367117788318700285176177091379146915298246382708867295134052299732123530450839803238367884329603495434749970741866385943431572410845773370113833157653819958455043490418010645091667898986625 (-574358843267321561914708839/154401700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1966273447534556255371345897698784030685282070322564574342707865826040106928784210643776832793668430248363117475804692525957840409302316882922279043807069732271883825411605027677986924129167050316070838143826456077925622804114533934629601007259777 (-28384658698523995545171861/7720085000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1898156632611717814811431304690844534462548671488621021802895757576875664472716435207249587257506879269803830683678465068657049939402886813504826582014671271134205473339515182954467068196639080547013899779080293988592070237918370530504421043159317 (-583073274339831893841688839/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1594089834851463707651785604670774971417421662058211822865354592067017787587396072698324682901628572001606192504941494337797110648662029032821027312512146248983236993297921571425104720370200911007087106622055663181950123041359608527753095297360150 (-2921292568348160552905772121/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1381346131103284569445408433106982076336852438757013213355397406292153192487024592692720476532271803875436982619121403258271858012295788915972825603766468803435935960206225615404506333903328277723502961394779931290718790719271945068033378474147969 (-358388224553403984762806889/96501062500000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2186810419198095287642791896230809812151373191600174246291300458742691001809992568312794841083122506412703619856744671479720087368470603733740664875540590890885016489115927171665106970544958191380255068097451929629900203475164831486972829629587585 (-2906998672360151344732425183/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112657175834440698670627009827175585017785529224480144055788266084111279728241173599277774187345292138033892715484306372125958019191740546222694333210418968766407242775182003180585153666320256423546870403122583950845071283993777491746604899754113 (-360127050589160853464221173/96501062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1906739330923294653787215058489418480063975526467045703584532432595748955470207661495344319213462057754821321907632501303525251157750749787563993598556537072722326123858450853096564780879521952811738632732211253271100193294061179821365999185928321 (-2841051422444022617087325183/772008500000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1409132398418379490370370828283811185069338127731985701083529657615428784382810768266305770084417009774899384539969575207469306389239376325072130232911213104358886372781005085461250925155712968601728720780930569938902646559271755436235606859026709 (-2919200586906958495469545431/772008500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2128833778848607494246321396779617793327448265480239555695237594137727840690390076890375193538483836189799340606688448658795621144006217703388623763223829291857681823243158478437686554218721881478416757150115624768823825315759162032787247103451413 (-1456727406732111551084976357/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776348158020457001813722479326130465460963270066164407074776538752171930846587754551465721462075053589632430764542989122754391302726765891896937374331762398707528165413018233268216313129273662107894778888142568826713805432599946360793579753853205 (-362272245284490984055309281/96501062500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 916979328687069458876432600850668328257847963307362472959342055788545331345362988485537633242448947294394709412157072761402314040331602065135723598587282288581355423128886986819921201720816349973341761502875360949048363654541351996071246003536150 (-731841575152460493633645063/193002125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1423595295676364778388530233128499402868118349872344711311958073237335540887458615092847470881676702039782871189328919142847932575957804711750850319478816219000025683926232997778410993128728173249615249001851810968678426169590994682504104742596737 (-2867560579857522348110416029/772008500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2727312949019040688094036329965910263475348035919613351995549372613241537461726642728123490787023755090654531813758696304708736602046520360285627592231889895795322608081550042589156769442211565342192193966072607012814984812146645195748738366808193 (-722270490899509498212834783/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747158247620309612587962742088614759615367880789263094439332315055734969252121209182189855886845832831818457787252467180530051928695772747380020247440321500618181198214186135430279556731408725252504046326722340954441057325655885697115435542974739 (-2901641526382928690865281217/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1865836688514754487920411086934119918538532193638005908010893887931776035525572277834464131607897877185569614406905105419698108052835058245919469529902452104650339260124365394236344339866574480906183402750630621377615754646668304826471080732430465 (-145529163468091375447974099/38600425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2142945433236953932204875538330208320185579917142446615837018067961303490005048783275527792020824365886757353102163471936091951157404851429968012141273758320650127262800397078734766239067979181528312731740017589272755009664007610891943927073104001 (-359835562154275835342368041/96501062500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1906685283540684323962031723416761841882217578062544572205303543154916316194803701955384020700182994576166552045242077038121084283927784984362628908738983072726094868363307344144094559651911537941581618991326500947186300042585253879645482056675605 (-364843038823395019331119707/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1472706211757916991090877762677431764989376841535539665191349640394037445181851396799114865111258644276534462320755948936359100734792431246883868231956387835345083417419253093068938588662699260365428251710920305149059264229987074792421723790315798 (-72862695506247076707506667/19300212500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1156613050888542353138135976754552110499833880899928100933467208935761055823413210074403235757837866186927883107999939911623066937825085369684103290977655404482329249125875712132065124356548053097361981413180546840616169854232261593837886451212565 (-1455142148257261157625314133/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 735801796888692476293920592250217511078096775179437462362229910911033352874828177760396057391001233691637783416646427841982932683089235979403356808616985009086192312058404107624444665819425238366005882792935532656902830450211451488989011292995862 (-57754618482053358759393/15440170000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 358593705095767807707457637898752265591242667598083386035571172933350801858268703951421116873822849783525236269510479301653472633341534008638739643226177528576599373425452698723521073726225819154472103763832173252169555129322884911427066676744461 (-2911957395297506503851814197/772008500000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (49807/16000:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤975) (j : Fin n) :
    Fin 975 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough32 : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough64 : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough96 : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 64 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough128 : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 96 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough160 : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 128 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough192 : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 160 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough224 : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 192 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough256 : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 224 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough288 : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 256 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough320 : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 288 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough352 : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 320 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough384 : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 352 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough416 : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 384 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough448 : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 416 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough480 : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 448 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough512 : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 480 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough544 : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 512 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough576 : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 544 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough608 : ∀ j : Fin 32,((model.core.support (supportIndex 576 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 576 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough640 : ∀ j : Fin 32,((model.core.support (supportIndex 608 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 608 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough672 : ∀ j : Fin 32,((model.core.support (supportIndex 640 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 640 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough704 : ∀ j : Fin 32,((model.core.support (supportIndex 672 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 672 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough736 : ∀ j : Fin 32,((model.core.support (supportIndex 704 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 704 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough768 : ∀ j : Fin 32,((model.core.support (supportIndex 736 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 736 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough800 : ∀ j : Fin 32,((model.core.support (supportIndex 768 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 768 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough832 : ∀ j : Fin 32,((model.core.support (supportIndex 800 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 800 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough864 : ∀ j : Fin 32,((model.core.support (supportIndex 832 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 832 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough896 : ∀ j : Fin 32,((model.core.support (supportIndex 864 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 864 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough928 : ∀ j : Fin 32,((model.core.support (supportIndex 896 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 896 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough960 : ∀ j : Fin 32,((model.core.support (supportIndex 928 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 32,((model.core.support (supportIndex 928 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem supportThrough975 : ∀ j : Fin 15,((model.core.support (supportIndex 960 (by decide) j)).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
  have packed : ∀ j : Fin 15,((model.core.support (supportIndex 960 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP99813D32000N64 (99813/67813:ℚ) := by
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
  by_cases h704 : j.val<704
  · let offset : Fin 32 := ⟨j.val-672,by omega⟩
    have atIndex : supportIndex 672 (by decide) offset=j := by
      apply Fin.ext
      change 672+(j.val-672)=j.val
      omega
    have valid := supportThrough704 offset
    rwa [atIndex] at valid
  by_cases h736 : j.val<736
  · let offset : Fin 32 := ⟨j.val-704,by omega⟩
    have atIndex : supportIndex 704 (by decide) offset=j := by
      apply Fin.ext
      change 704+(j.val-704)=j.val
      omega
    have valid := supportThrough736 offset
    rwa [atIndex] at valid
  by_cases h768 : j.val<768
  · let offset : Fin 32 := ⟨j.val-736,by omega⟩
    have atIndex : supportIndex 736 (by decide) offset=j := by
      apply Fin.ext
      change 736+(j.val-736)=j.val
      omega
    have valid := supportThrough768 offset
    rwa [atIndex] at valid
  by_cases h800 : j.val<800
  · let offset : Fin 32 := ⟨j.val-768,by omega⟩
    have atIndex : supportIndex 768 (by decide) offset=j := by
      apply Fin.ext
      change 768+(j.val-768)=j.val
      omega
    have valid := supportThrough800 offset
    rwa [atIndex] at valid
  by_cases h832 : j.val<832
  · let offset : Fin 32 := ⟨j.val-800,by omega⟩
    have atIndex : supportIndex 800 (by decide) offset=j := by
      apply Fin.ext
      change 800+(j.val-800)=j.val
      omega
    have valid := supportThrough832 offset
    rwa [atIndex] at valid
  by_cases h864 : j.val<864
  · let offset : Fin 32 := ⟨j.val-832,by omega⟩
    have atIndex : supportIndex 832 (by decide) offset=j := by
      apply Fin.ext
      change 832+(j.val-832)=j.val
      omega
    have valid := supportThrough864 offset
    rwa [atIndex] at valid
  by_cases h896 : j.val<896
  · let offset : Fin 32 := ⟨j.val-864,by omega⟩
    have atIndex : supportIndex 864 (by decide) offset=j := by
      apply Fin.ext
      change 864+(j.val-864)=j.val
      omega
    have valid := supportThrough896 offset
    rwa [atIndex] at valid
  by_cases h928 : j.val<928
  · let offset : Fin 32 := ⟨j.val-896,by omega⟩
    have atIndex : supportIndex 896 (by decide) offset=j := by
      apply Fin.ext
      change 896+(j.val-896)=j.val
      omega
    have valid := supportThrough928 offset
    rwa [atIndex] at valid
  by_cases h960 : j.val<960
  · let offset : Fin 32 := ⟨j.val-928,by omega⟩
    have atIndex : supportIndex 928 (by decide) offset=j := by
      apply Fin.ext
      change 928+(j.val-928)=j.val
      omega
    have valid := supportThrough960 offset
    rwa [atIndex] at valid
  by_cases h975 : j.val<975
  · let offset : Fin 15 := ⟨j.val-960,by omega⟩
    have atIndex : supportIndex 960 (by decide) offset=j := by
      apply Fin.ext
      change 960+(j.val-960)=j.val
      omega
    have valid := supportThrough975 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285020701221218216195070847305639130233683770625113192938473231520545596616451549263351023498554022667648409787763995243173408882331056778748122759530251697949787640898278172545999887889106443847236938346653215759757980530438964515788575589110016 (-2920955222064217668542771199/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279148681011263253006057427981898100839352570885608715986647034240496088908436176406537400361617468413548104233773716483105919027312921086165457366217240894415487978310892473214001826088022651006923882052635258512785042160513517001304737444892928 (-2915733940762340834699230479/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285036667990153466378445275268482593810568699098241500320481700338847672682389519464302271415654211598086867867677532602370073440885404442925414284120695485982635712075522138789738605838434381740935026432471639426615379365518728171575876291498240 (-2920969477987401596321744421/772008500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285004682358420473442811993302562341878433375504163593203751772115592872826192670198376403605616799829680484623651280619665954207683528514408876367830294644865630500964673910547839655243761605722738231094960416346512800097900574790723884224843904 (-2920941114534160002714130479/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279601741335660146690109291458815236102411940219895997185723623540979038202929872484041601879306692079759286901566995624000944555731746082452908335838255963014162553981825398549546592332155747631552852059437759453109029110282652222360308269814017 (-2916136862171576109841539759/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3285003197683332171135234195865373760750183761959527432210049561313199512346557052520918139293943732552084986201872419458258603902913924644159720507453783378525339444144120628378495989361028218183187205949230813224890478268415110762470198167613568 (-2920939686973922313368803701/772008500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.checkList model (((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3272185242282689757432688951007420476944624278706685520262369272263879715388876609188320395509923698220679041009368386863135183915106564588598364355835729322129401694687180693201848395523105262054955381935596526011039973205384008005602266612601090 (-181846394624912130072413793/48250531250000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3290942106413066528525328770639339036557764979539473161779688094806805340840655770548693623999108937878333573451272591946169090085626045705719965163117880431490117831906765100231981350380973649887497906136132647650373054800145916475019752030441730 (-2926220366278952985190458363/772008500000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3285866471130007893662029154424933849367517149939622740967504554290932859854410430275569781777130287162513808411129791889146930996290008026277132346273016685747019646780930078175439459132436551088646233281354279013060556404162795688065315501793410 (-1460853634537503175687403373/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3279523574494593603827846249168306241058468426624960701177269701745538375142029885310164723779508285357789389788512810997162772370217165311966517230597088384481836562136056581297661393106689104633540821387038299183354410715725550450675164404068482 (-1458033689193424887296003373/386004250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3280690893771249313896961072240129377562114127593514030030258035842255686411934754211794401456401018182021951513611132375208431741752214889793919385400916495016497235122600408308115532589730337093281273634148836562949539605944745080410101537411331 (-2917105263208628340811089759/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3275729995220912430116173560400169991309506168245703677237793106154543151103169167856447873063151481745431460185123937864018889370516870109026798573585594765514027740880827295153437753358726532805517123517486314737925607920594250406579213615337731 (-2912694188489664650238699039/772008500000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3262266779189231656329973352267932422968555400537537696908302644506583027305493258289899261684517805426295536437222022425836687337003039782744273079991864104389892953962100289262889452406049081232699474559655922062803604108161135400462534199312514 (-2900723065270462815795853701/772008500000000000000000000:ℚ) true)

private theorem packedTree8OK : packedTree8.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3276232883325035454385460791734388539478606313176293048394149216005545072911668968979713495209625562135873258014198427390278385334959386073379956447036275745597818113529405139791469444544557360461812979277391231695497938463974859056302208504426626 (-2913141316865463551524603701/772008500000000000000000000:ℚ) true)

private theorem packedTree10OK : packedTree10.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3290907073290362616068521553730583954833971241616537557988848376684716157138082488778224503990770334702204706682429215361052278114111727560763833689268587000593478215981455222092809641564962845046976931429459778505433350106028543029229406222651652 (-585237842377380543243388839/154401700000000000000000000:ℚ) true)

private theorem packedTree13OK : packedTree13.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3290874723001590261374377867567796990223758046584207525011673975787471301238646797968026194247234759327304819565294798319971605422934464901308074662203426328304487216963647345537961686048705725079210274328951728254974426016989203750137588430770436 (-292616047294917334117628187/77200850000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3252582556149660030927137406662817850547852467051945820433700052497182874402823596811894477155165197382381476616283375982690195007635448178639074269223884276535456125912799554652525859985675517810581198572944900199866237665563159446238106247409793 (-115684483529932393940487507/30880340000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3261790328720457042740805763954263068918920065832836913266672781725096467637674343582630217137012216919751891888135825149217323137278809871634545895295423068880160115282950550867946447316878896494265446934769655363731291419647919088076084438208775 (-1450149702258691198095292923/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2576506269442577927883381315118066843129620549660929386753721702610567998264541215225591094475477660441181519257625089697847627742254029469278555912801543569506385973194109579391475231934001303703235343383264830352390830882337330510847059800723719 (-2925316109141227760667118767/772008500000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 975 29 4 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3219821559363666215736271555977233002702666518626819186839129129885613787956647511109479344804460002235393041289469726239888983432147619221842567455102023853277305101263943279708334040768348745305111363177117017254892695732702079553116458137981058 (-572596366644962714639433909/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214381683792211367529900819970260700845372702293647082969622150661841520995653975987261249749099959472397130095743331991652267901164201662428253630139429462090932337409830320809372665819346059525855064482408919193990598091328283777753065656746113 (-285814491443926416609563187/77200850000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3236384334182449361019747178724200977579751786758507576143786893024620018976108419746537919151154370029181843738998401905592807892024086904882476446216421536524499685804269506356855277399801207163140764674973259950139861982841386506306165806547073 (-287770903579118083472168187/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2317947888778788031405365171827887264376164919070083765080846817199676384393985899563652711062932351273840671251500248421134515061885772690593135486327329613828167107611235391720736053178570859090355645249988320696594907265279067287165950118756481 (-583922241249672468576573969/154401700000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3281206987669581791184012188446768743183021550808773239040389103076510345913244746019618341270691595576396716701368227123845507011020563479646868822624889702035918603252525402784586515665382910419293319440567820861894782023736642572441137436528900 (-29175641629088431072108479/7720085000000000000000000:ℚ) true)

private theorem packedTree19OK : packedTree19.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree20 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3228831713866095192790710071978750873159107421910794847393796439496587052922057365042690709820753311210048246926746994642712876958691385717466810855500639087245736129029421343395451928906700899427513506556584411446155926752577314473612215601697028 (-574198685791790895391905213/154401700000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3283014280050205626725808301737778598115965255949511043888475733670440572178560722132590825486549065081424090034038840675380496967361950314801337374612061033874401310369559554210854866896445290236347544149562899652931056659560276166644510518354180 (-583834227994426243124700789/154401700000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3220717469615359236208052901872647963259174842732975111702944353038625441355694598229367668549323103434852028737476061965965232538512139581081749886108272574357012382962057615052609012631220189438014004178653764399250486962761646529526320874479745 (-2863778427663193176678942621/772008500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2661724587865900431823937974593814309266412603786736682901535721785925734088825487472726020732086446688043350309096911309825731371682354295473368163289385900321959333173291075412055789760649349803494819013046720799318651397646027786521977624269063 (-365852862328174477798517103/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3272655024737030595724943854802063201078871025313523783664445133484193242989824140961325923488709645710356883618642429592228833648352914008495504411044066953330175314151455203287489092524495087717151229839671366655446382324747778364808025222344833 (-363745000333323511070623539/96501062500000000000000000:ℚ) true))))

private theorem packedTree21OK : packedTree21.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 975 29 4 :=
  .split 2 false packedTree19 packedTree22

private theorem packedTree23OK : packedTree23.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3102191090706301557241341504014770475991341892284448904059595248837823878527364618413897485262030202881450852098065640177520962768843094307850768337741091278468330744882271992345640471197552921556873121056985687354023388663420652885814771517739137 (-287710118365741448658953187/77200850000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3211635347441531711880517763416841027284521599258400999824061989381901164315838151961051896451508254664546639913791097136641546713128262562194746211544611126746293890205014793347314949962202136719387956009172563303677044055852382831644719238267009 (-571140568037368114149598839/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2232492855843098425520544816717445221709667482949388429553642366946353564426588488679357119750789833327843435379379059626931084943273860186425103429721266250935986240716222532022354241183799791467944383598603204332560513620368893450254111212654721 (-72947428717348142073106197/19300212500000000000000000:ℚ) true)))

private theorem packedTree24OK : packedTree24.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree23 packedTree24

private theorem packedTree25OK : packedTree25.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree24OK⟩

private def packedTree26 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree18 packedTree25

private theorem packedTree26OK : packedTree26.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 975 29 4 :=
  .split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3257024860296252539386697353403520553234359009108456724515699696483475001616455074184468704464676082254401710231953399188033968883639384334336937196796873965638728526023064763281020846794339491536893079223220235645858414013562651807557900249960708 (-289606206587774884622003187/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3177043433708153056059251352745090541584252174728840106242636930011035207966702487629284589144053833330326913423858497799500111859045857217275875195785220091213355095178082813188925674752483244969010935921521993021782567353682828570165311323705473 (-176559041491752705639586797/48250531250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3208648832336611137930724048988107351955939100193276430549342906644984490903893410769744390693706993498205276192533922166085012254892254229517654634003806553850820049330985563078738841195409052183421479254105113618562303542654880122728381265469569 (-570609472536676181282788839/154401700000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3220116072016762313635998924837244400088804110237097845792860308885137510523845620484444298379658132986396191466431613858437302112077268571379317397995703079453232139377448500452030073132509526971224682376075694435508510869697468807912984156410116 (-1431621851398290184013753169/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2886499759921749965721335894125465537099450084002610033231036808300485531257421320618016250925044629665917722687510882928188294287394591908362705458576470455385421688469749825780617142682731626631981140627832059417730416882414963534478087230165252 (-1431955859908736544463131429/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3093996674000782725208565883901240561378131031214613496487934165935389715373896322110102914711400299408176231973471267578528348458102672411626511655770007693104550661789545435159929526401838482544484214162839713425800825174802985501564697108164737 (-2844271478802307195385671809/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3130018850783081810234585490176785515564101459563667548643956958555694161423589721651944093965682285960656793090019778516457289865821407661566058601713102135356551794609114533516865161580002947765385868958494790889114159227585189862458412581224577 (-1457344729439118565525730769/386004250000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 975 29 4 :=
  .split 2 false packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree26 packedTree29

private theorem packedTree30OK : packedTree30.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3291677671755193558346544592455328476614678325550683966344435542876635769724817398550901141247649726990162809805285700701492789154221615741058923868353395121292635122090947871087308542618180486784597031237107956273440424184127194109788339298210053 (-117074976809827875585393507/30880340000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3207166188908687825272065847683931667697665332065694234571092466931175239803937400267430974797565186264154462891728117264321557442164116966754697790227023262413708919423217369684735804121249063167588214017911377328455953871720545036094768968470789 (-570345803702839610075188839/154401700000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3291917173289218168203026280460889687281968465873030955523818507567186817217587962136087349669015665990794396895446551444294767304771936827214141465122538826465538176468456674146254624921359768834925357551902485929438969625708014733042518434353416 (-5716967669880175111091061/1507829101562500000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3196330092422767502070152961534685603117183958524986745352004407077168631990050184528983687011569179636881986137743827402292387246054190967930417349033979702569344308655355792317604792666148369770641936629764974259980801474861859561377002263580801 (-2905040076115324013390756559/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1350610022762650328337400140409776025540403605989754050273152737113530617038728232620517103412981210586795358898168876810263063352279561931118174578987524847446899756719610657030912745064342740803001535030594377579954990186506635759693682054127881 (-2926016361857514412724752023/772008500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2864209681643750613765865171307574569701606499514636324173117724849541211146501573313306434820363923834462736967618981231876402645120951674338368361829607851203685198853426207154575883645779619077656777245471525488847944542453485888261156415574277 (-584898571459429744663526517/154401700000000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree31 packedTree32

private theorem packedTree33OK : packedTree33.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3243942528542118885581620473038142135804617901642083395165869516886727183333400067539510307872252079184180982087500684573987653148543558021348701782348734276362745507931359472253563079255913072289607506047355601365331786798203532082498821213491468 (-1442214790032766668724478169/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3270578433132885272682752698360613967307535677573750600622602357013815606219320248687264364965081113430690906240222510081910523008073349814797241746070751746334229827816922167937188232513678655080916812552872944811436322683455228537749588648624397 (-727028410315365165848055879/193002125000000000000000000:ℚ) true))

private theorem packedTree34OK : packedTree34.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2696470855714627469725941217354025090054658510903248845750518008385472551770914502489924711139193001926254531715636447906503512368804478340030754599127833994223526819912962077219582957957873628386676177829760197750397663079045601904760088423444609 (-2900565686531930026173731289/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2350337768886501767653645053663638744967883193805853588370552698904691284351930620872343185206437512976223492800722512138255924073114011346304200830092369987294680411285428523234873068542069588401643902290109332448006760299229615839512154147287169 (-720401464519478047350674313/193002125000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1759096962805341586605559587959161809692989348618060220533091329979305347198519991349712544407389185714344419501556911246995887006937881907014836088495581134404708931228302171170994224042558420090907857505636153820082800952759173112402765527019797 (-730668594883233688103387967/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1333680767619372295099591617549481877966948286508783643321237358714543876125146743378140506080349426209007318723760874635485626700075260217840051922599250949921584084054104016457451579152280891073194472233175413347796264615432294708460728973512982 (-583625930451411371223964167/154401700000000000000000000:ℚ) true)))

private theorem packedTree35OK : packedTree35.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree36 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree34 packedTree35

private theorem packedTree36OK : packedTree36.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK,packedTree35OK⟩

private def packedTree37 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3253005115517412643929254399723365517609461485108672802352477782726267403935038079071254410121373231487306841180313851279435028296635117136332238222840869370588322969661032070856929343789175369740161769979837862886323969949861178228339928824209680 (-1446243920377662930216637797/386004250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3045050687088718469653967239334475363719720226928023574781184412323564645462931852311706514231122882025395265668478405503906983853712000137077074292741001464977502982578979406740842466431322116854102667590338457362010276446147898332568982074187905 (-2855931116628565807219725183/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3083960192261249269509506549866477445514732856303644361979895435247913279304831417253021638267816304713415688375844191510269073798464750250734337866755906429293871103898332610696272225696951654049167344724004508926762121176691808922820725755764865 (-289957813412062748347108839/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2758351983171606216954737411970266055088230476527663547184485607574339401231212752236937490518643101092532236321002401943388036728177873228002371351156422014236705748951512667317825373773704186435952141707532282353830433231000969479339434017534081 (-2896955980326060904593581307/772008500000000000000000000:ℚ) true))))

private theorem packedTree37OK : packedTree37.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree33 packedTree38

private theorem packedTree39OK : packedTree39.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 2622900282205908871923898977256119731517083494116071027835095689195014992425928825961744890723679494100550225249274895745291703771246616543599757037572128104259082765238983331708910902884492042995381111796148717740912694816789031271876280721707269 (-582604653202723006208878839/154401700000000000000000000:ℚ) true)

private theorem packedTree40OK : packedTree40.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree41 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3274184266125190380085172943374250777520697921867494420457885627052060107763502020490014104058561093746710650311801820197467367193479336102887036298153497610852723480552630526870078624895947465685318397995450681744728799256144333786102311517466885 (-2911319731000567907326968663/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3110939864252347603775427452148210729193120993370869218214445189565792582635373871559278642983681279505440375993619677928161666091251750329426661749799426332450390277368198310910460862457848733600585285320107249208031815797311362095001912503255319 (-721925059950268066110053973/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1988912268176781545306807213384569140883060136797824171208099575934631486575518146921366443227952446555882746417865367596029184481730706332496318742141206653028679054682737928339079566574495965801313969083419962438655945482919456637311422460305538 (-1451784613263408567184142901/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2304177813848537959082825999767805596309304311742505700506489418374956502420063199994560736654294543577251341961363891707279705029641056338112143117880555633655608857950929471846745155900833097450017911930353543373632089934604441807468832539291919 (-729045763460360041435339851/193002125000000000000000000:ℚ) true)))

private theorem packedTree41OK : packedTree41.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree42 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 3281371317759647933408921066986945001523401161976629542385779854982913082947881428502876954125768006624443188194427327752808856999473217111101845369765497440750031189798861841745432483334794650224623892867683059110718100403144830857851386266226949 (-2917710281814484714992236223/772008500000000000000000000:ℚ) true)

private theorem packedTree42OK : packedTree42.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree43 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree41 packedTree42

private theorem packedTree43OK : packedTree43.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK,packedTree42OK⟩

private def packedTree44 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree40 packedTree43

private theorem packedTree44OK : packedTree44.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree40OK,packedTree43OK⟩

private def packedTree45 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3271100569919296980891809557397012233064067255601746098033034599448588999306817175983877908400485220344777519190028471199433039156951021729535858190943462874956806800910840043430530450607244438663119068222391371553453581124246142564319232878940432 (-1454288888530630020233292087/386004250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2471777653351826033457654241316238714051147747231557688237552150564021680266753038413490443640554726692021696003009147030796398971390486623536392317394736145865464471593754065837371451892147859465130529154983089470041700483842851681548318123675916 (-729788423368646912602079313/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1873267383145326627043282754750236558860359235634272173861788619974843028495079714124735587864483612216323481672454182440290898898700457436067751721354721095563283174838692930590437712466605696647233315996289827525774890013984037890577086539993357 (-2925747323827068509873256753/772008500000000000000000000:ℚ) true)))

private theorem packedTree45OK : packedTree45.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3206036637682530962449931263943172502941030471680121017244959311053432391564407498351031079549689663794883175815876458166413032588031465943806039207597010532769849474525911123603756576401459026689624604266160753573261770791596941970042496970354960 (-2850724631285458614143589783/772008500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179870802062351461292913372087421622100248924064464396861276114169164300927819907954309546295809294956712518443078684586148138867665217912520382456040941101700366714837964943355619706625935164056784025047899699038021916637469996542530392106373249 (-565491731030013894834988839/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3165374330309819650638205804115765898216635048700878906753445192649735589906273159029553643706581812134211943044569481084002800242369809067644011615723021898603371209204735249797029494061076666439840485149640999551683087956777267833635474711806081 (-726919691903942316560526327/193002125000000000000000000:ℚ) true)))

private theorem packedTree46OK : packedTree46.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree44 packedTree47

private theorem packedTree48OK : packedTree48.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK,packedTree47OK⟩

private def packedTree49 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree39 packedTree48

private theorem packedTree49OK : packedTree49.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3267441262576871887284547787484889148442341349210440137753639772235033209572160535050639928889557748681785432987070012263598972761920831867491570498925851248818182810034803163589081702426964472568482459648120125576186250159778207793967072086986883 (-290532405436380771818318187/77200850000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3265816689419867112858002487173010267131975289533585954914459768433647213047743867899733965572572163109481275671552859776156321385251203543957073266789395002744528643444716739798315115658344989662055919516370991250897774384931479941486714345480323 (-2903879531862747454254779037/772008500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3251226344526647399084979734957244069739121442503977636664920179379425075721055110248800610008047018468048346874982215904328391935457025540805996441811786482058717530360645987018304492763183949509089310523001485128855638496391834582762208888938627 (-2890906128057461265604850079/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2663756873639771613036106107480810053054279146348959558566847278065185008439143648706832000209380475941859283355653440603400922038326216803058059722466454278005952575076848129502757904955214238749552263032355131409321724937989343031283177636086042 (-36270981621888415398650181/9650106250000000000000000:ℚ) true))))

private theorem packedTree50OK : packedTree50.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2494688117441396893390392652965120897412607195944902563433586154709858496494402740910835698483171937952207162123024510830445207966523972830375569340724585938424735518388279509784158567151094454156031493693930303676357177020110648075205454449447191 (-2927106741335505261043051317/772008500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1938138542042961459030238446560751120297176040215514294665914762453860872215023775026934204468324007390574128502611956450251773617053113911492431874551434145301289480588202349310137661097498876536693539623188551514267085361971790865528894414520451 (-1451281016018561678284618071/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1150975140497816912794882046081275943574930618459687474713176045507555711703684963442093946122294120727806806831577140748269884938712459814617948656787067564718234075854686982152337560111408207956479380512818726594930618698707622629189979438420248 (-579929952915180563792018241/154401700000000000000000000:ℚ) true)))

private theorem packedTree51OK : packedTree51.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2813900502531064353591925312812995331806461214505711282682483199969731460688055341557101148891511250607913049788228963643807429000181937986987716341991773186487272399356215952341069647766283463674715722042150454196056126929784386956841823172526211 (-144631095093440147714261499/38600425000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1902476724556282298691679122221705569721963334886641579336758908386607698195458517055264084910489109737553892997462374927176951244625301418136033149270647930569278343294291388132084789610583769426301542771892753545872884595422789233184054998532375 (-2911411628273852514878943783/772008500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1813797498266844060953678726749803751085472781370365529860423123185377658906556182439717714978932045921833765753439769172544842636827532709678054037345198736939530034170849156660793686188440015706681201505935633742108248937784874827226877758599448 (-2910173102020628071327595277/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1048072231968173519427886732375800954795142752413750039339697311928418923631645449799870487620785826685262685876436227687665086056987045294311894491886445228110906373390476029403821738834354437504180650381607359820423355533214682065315569462710552 (-581319075801152202410278473/154401700000000000000000000:ℚ) true)))

private theorem packedTree52OK : packedTree52.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree53 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree51 packedTree52

private theorem packedTree53OK : packedTree53.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree51OK,packedTree52OK⟩

private def packedTree54 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2859869351233504685201827175913146552614467421574259759760098426865806876318844854951752084762911301962226117034648529425640061729494930313604773126444136766473531165922490609620922658563407366527078846334774430360524335688297772490316594908086553 (-731810590166839438731219819/193002125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1955583943178434407978112876253281520216580495002478726951414151043164285113463347932367486783542798164465120425125352061653974296511678955581645880039155158239583310827370403492126138632258981930736160603374935186770004539690053133478899726237977 (-292434238910047577983264713/77200850000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2029940639123085847782593769374947761556471928787807419968633314079233694328009747410912442812389653616633275322924087134911445224107515896300011081064853923512341351911445283517482113549273090960845412869399841434097459064940905257714946863644953 (-731853391969187942040731589/193002125000000000000000000:ℚ) true)))

private theorem packedTree54OK : packedTree54.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree55 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2133577289709660033643776014738079613224264249940692624026784518185790766462895064391373260693588987056015976872828295991383570169470456977749978879501595317641598151944754724543144495870164500970545240732628236591951936244365253679967167202099482 (-1459973782156799426363653323/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1740639482104228078464945667724273572394278664437609182725371451566863266849468230083992039128230629076504741816374340525136452715891591927446051730668861055148809820990901593723585744894796915675937751038074202497871883238644600618080075489505562 (-2927067423227251558315864899/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 852034795583741693090953419853304833203557195105542412785156334715091443819741617694957290837139571613034880572386207949718718966024745682372077369785138852979027362243627421600890519927018765761323253781629625009771519769816287751650998697599258 (-1460049797699231006562637491/386004250000000000000000000:ℚ) true))

private theorem packedTree55OK : packedTree55.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree56 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree54 packedTree55

private theorem packedTree56OK : packedTree56.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree54OK,packedTree55OK⟩

private def packedTree57 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree53 packedTree56

private theorem packedTree57OK : packedTree57.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree53OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree50 packedTree57

private theorem packedTree58OK : packedTree58.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3018629669681824073301223313971520217692134632607781917419550141530934793644472922300229292011518496732144052619446499858133713716498944862414970276232958505495099931645461177275001333387471687897965591291859773261237266710510101401092103314968837 (-1451775205604687870029431429/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2755647478192719832875893290250997394793677555408603397798475339739914104140858876156375771470610521106210686357238465597255928337457521792860113384672005594312519335474673894856859777867765142059219455531324969380251877102147358597993757099004165 (-2927412740402772095871220953/772008500000000000000000000:ℚ) true))

private theorem packedTree59OK : packedTree59.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2359299059345664480647790632290452643181461047654692928161812188837976202398416249156470272705054078015582570639592938047192264918396995509920268923056662517455224982296247114696928478616023777174551732988558910018981267619611248807131008025129091 (-1463971599398064930954259689/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1852250504920036317928271229798327749285947994525232931056461999463948936437703903836409594432523417458435229847514201556381039641691185071205298829437442388707684161338724492529267595999469004427447630148899835037788877635384671974240377410523406 (-2860629730750366418769599307/772008500000000000000000000:ℚ) true))

private theorem packedTree60OK : packedTree60.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree61 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2360734115029959771989404550143014820085013502659654391172554608766685613532421780702123802033812111890777394785596544064342969287116842879617803806822634162576265556714420634735461018446780758142630415132075390590750709351212079306004450506805529 (-4635044223627978852610167/1235213600000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1865010349616773890601773513652796260827767899089693558472652187447061085032939107081493694238549300978616146924606815810023959591922743565859105452213814811898127412172165375796733342897466028837298384308136378850357966612218760546802714070323482 (-1452781764472941609699315069/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1406957714070662589534532773953456293717757197000910499990342924178543947976545723984485410067732306460166773494980102898797202243886103482380944464247061379400334394602027431928761450056357925219882333203898961520699520793982718798747629159711002 (-365651311671996359927309973/96501062500000000000000000:ℚ) true)))

private theorem packedTree61OK : packedTree61.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree62 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree60 packedTree61

private theorem packedTree62OK : packedTree62.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree60OK,packedTree61OK⟩

private def packedTree63 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree59 packedTree62

private theorem packedTree63OK : packedTree63.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree59OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree58 packedTree63

private theorem packedTree64OK : packedTree64.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree63OK⟩

private def packedTree65 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3256899939213361591611675475347953482570661132672397821022130031352547063897578833947146171751167951510229749712342429404927009424625291535629499992565880350125310525038521222678235969444426074137613007857714931884516554794057036148964035017404547 (-289595095152796792318468839/77200850000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3272191675874739559218370848899640375309994889451696171379503080361344262459273537011598578323363878944726677464638078996143198841798497634984736640467345310329949254775409070788670237261684977685124563915893868284295776526695858224646119872295183 (-1454773981957625473463494887/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3214587636878620521907328127451021525669964137793084001201216614657819986982919617410302288303785699064806722419903213667968515309025570815382406693242436654932894176394173394450877372008475399376818870652621614211746211827165213744549492315791631 (-584705834656435479057662703/154401700000000000000000000:ℚ) true)))

private theorem packedTree65OK : packedTree65.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree66 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3261650248323504321688195077571061500761553197436116619608085118494044212848839946030917585098559584444767781975059436602906121694416349033011964890690650957233400285763405519590896971692751733408993412444719510965304596528158635991603928195592456 (-1450087406924929153109404353/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3285849175967571913497797744755001853142807740630609467589325374737030171166065478660430724416738055845889483179147480263481959250614599630710817296927643260063726369531320660998345071323696626914069923937328152029526352679713001100098057351831816 (-146084594594083900085139369/38600425000000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2497585109243169653808415674651667947047647007579669953698368747285752211135937976593328314856499095941118439851831035966287580296812041867567213877153816405502828605141856874711744094725574615716504791887934096024018598728084736575203512538358024 (-2919842538464751114110438697/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1849929488911835451073026619507479193476548712681972209844848332873199673126075328221371150644848861193697686639818477915031496404458156055698422345006592422274232712464516589562721732626449215384600838779974160545732811494005698644461927219327106 (-2918338727160918519309565617/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949004879016211642313061312118385640942976872554630847205693390041344952781535944404140080804681358537438770321269624609525583166708149277974357000825492475159816846228540897865226851548539124230570205842630069529389620249742709306530408153157913 (-1457844899598408090482963283/386004250000000000000000000:ℚ) true)))

private theorem packedTree67OK : packedTree67.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree68 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree66 packedTree67

private theorem packedTree68OK : packedTree68.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree66OK,packedTree67OK⟩

private def packedTree69 : ClippedChartTree 975 29 4 :=
  .split 1 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1816047301964656760700911508408993773776705732282023751733134102299528579490556225410371588924247440780940962289431903498437861345260697078585500574932051098024125410223402289547319622078394866746546807137841818113471198707934091766230133900267785 (-584863515417882407488408443/154401700000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2100717991804643494893567489641558462840790762602508248211508377440823383812268918680967619556939790712584121400688892894883482049048631089261689529531914713307181265171781004014677824233548072731522314090005715815690183066629700025197290799186185 (-365364134670809157892787541/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1559570956713670173659599388626896464683441856624478338215646905495694405246794391708108682414343581703719054455273560195044136190669911883286518000788990980438239188166857027617297699811486478780238755399295177202686552329026199841945289449328905 (-731010360196967890422307077/193002125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1990056561966099061619295471261113114009045662533385634866033831195870240735111356595197325816568898095971867704482070154959535727392071274846283928712096010766320071159358965004052600168400232750891905559939414057288099786301628078752265891737865 (-2916410491761350115480491349/772008500000000000000000000:ℚ) true))

private theorem packedTree69OK : packedTree69.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree70 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree68 packedTree69

private theorem packedTree70OK : packedTree70.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree68OK,packedTree69OK⟩

private def packedTree71 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree65 packedTree70

private theorem packedTree71OK : packedTree71.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree70OK⟩

private def packedTree72 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 2568771086184192151764672548029622382114247174838427291110108403123815760446852496278447825015773605601943887455997334481987561160152837957349996669384306528064067475108649083058384899504836438268501028732343599710510356874570154921051500901929221 (-1463902670489873921533984689/386004250000000000000000000:ℚ) true)

private theorem packedTree72OK : packedTree72.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree73 : ClippedChartTree 975 29 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3115767923452655103306140956348933374967818244149270381545913852126976915242788868363967636309899736862913620095963273085959529074600219824500743650768066258987118339705814306829582986336655083108254234730779735606049263032936759060305676252967041 (-718539727253954058779369379/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2222434338399618747160665408343662168381214975511079955812548009517089406587768406376580032020576687379448950780752903765343992675813079798771464151197310404813278869293253058505399728884720529062466371673010625183765269544636395159917418684518530 (-730087489392718454330465781/193002125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2305287230796739927160049869913552407872677289986246892082777597722232896673275715001244465241822758506512913768082824859204886898125019265639337193791115971424130647969855832664524837734242312730424021923141905583413913579365788582581159961239683 (-362611681269801434855362647/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1612994853927521118635007476237278833373043546755863276255001960195944157894487715873517276640809886540400403926689161509036777316730643756500660837302175942646757267812603233399235953212278129908385502790192057570624007304669132559448685561368706 (-2920068192328118404908119079/772008500000000000000000000:ℚ) true)))

private theorem packedTree73OK : packedTree73.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree74 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2518015228245297208013237724637868065120797567065729058063983815381903348974974570126794392325867846806872077280680774049188768160300511654223889385429865078314320748900189124357229616345066553509373311758581393188093891955881771432815546009370905 (-23606434023163054720320399/6225875000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1920809466503024583662350020019969741491081210035358796095692108674831344097578326949749828302362625438647692942185312034445936592520717608356874951565374593168584745640846197458130836435186905381989404341879246998454356191862571065370543413567770 (-1462262773550933161365136317/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1398378558141752155585118573684889060867445388073934943079822769604025110034210980846236241103298368706243150472154502874885989265514610685488039100834872119931977626234412792001571751757575191022861512815753566688356827529309517067008052080111898 (-2921326499689277432176843803/772008500000000000000000000:ℚ) true)))

private theorem packedTree74OK : packedTree74.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree75 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree73 packedTree74

private theorem packedTree75OK : packedTree75.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree73OK,packedTree74OK⟩

private def packedTree76 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 1717947760144373499358779947609374187132454213250754478894825209956124552427759670050300594358178058184370882563274985974731219434196008107208857118821037924403139778341382805541147262418559619625443022961023462961232429256634630532090368169709829 (-182985418834392472739177907/48250531250000000000000000:ℚ) true)

private theorem packedTree76OK : packedTree76.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree77 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree75 packedTree76

private theorem packedTree77OK : packedTree77.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree75OK,packedTree76OK⟩

private def packedTree78 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree72 packedTree77

private theorem packedTree78OK : packedTree78.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree72OK,packedTree77OK⟩

private def packedTree79 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree71 packedTree78

private theorem packedTree79OK : packedTree79.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree71OK,packedTree78OK⟩

private def packedTree80 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree64 packedTree79

private theorem packedTree80OK : packedTree80.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree64OK,packedTree79OK⟩

private def packedTree81 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3156620764128399374618056547340489269544823965449723745983085638209729946787859682081471979389113231713696254365365205644638900585875174533019541645720826017850390643665675639719865174607141896792447381978591841405394624158385571464857684875297043 (-729213346586717545121701149/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2127141718092401438538804621427951063196800311771941888074429866871476516948219353255080469805904875008190902187125085159964652940098427017991581745466971638442460022246564884000682834270413122864829330022009697619828934761582000199930445861843073 (-1447757491007061545035105803/386004250000000000000000000:ℚ) true))

private theorem packedTree81OK : packedTree81.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree82 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3281601286116788156597880338312927387388014631013664810561278972016982693721590204560768756321859219410016131056812862282862488967170729377104299669825433518257968083148436321908977613528487643681857666205019884179520208975049939608965758343614593 (-2917914747572299850180268663/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2368750162349399294181840961804455501185554196523892187192252848273362440416648651217626307632830865884386943867300667175451487100368438448999844669924331921686550233471475648686526853081375034570619746728902299530987085632211814322403952166867219 (-2911218746510037478455775011/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1997720220350919666442406749870710309343194272260134101455138543671329037927155722709483776100603337685698365792540702518567076961096541598477658004088128692607635056788575659397266849391509280390166538486110253787276563034688670457606244989235329 (-180509722223685574264050651/48250531250000000000000000:ℚ) true)))

private theorem packedTree82OK : packedTree82.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree83 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree81 packedTree82

private theorem packedTree83OK : packedTree83.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree81OK,packedTree82OK⟩

private def packedTree84 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1957323800053719459980847814079988604762238431514802889403761846296018719400810074780116642835879956471846632103986243114551847376295883186826651219544553414362806221071929846417644685467738680314686540967166408208239887282157950008149880700813589 (-582584696993508346432387311/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1413372187673504273855395708697032248572004774857261784093378473233891441442559386018390363850092716077526855278080942110184296442634427084946990599336087521201327928378219671555035320958291251724747296848622681371379228539122479974169010831352086 (-582528342030179681376689343/154401700000000000000000000:ℚ) true))

private theorem packedTree84OK : packedTree84.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree85 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3259183968579005555147223363990269865848787881812501882654590551208424626785275963542303934501242005228346934421075944756397428542990465399501931972705528059837430045506894864298090681584120079462829051533234028386247874228134670206796411473109269 (-2897981820032578180975517313/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1707958058693595709536636535618416885191518569181988525445017949718876542549778593773601421244432031827099921368401830319094267070064574357888179678670022043270271238812607845081106277087499229170444547466083983623945507478673449777601931972825365 (-582422411569398548643078783/154401700000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2782116448000281747762381981359568351247383365610631027906180022951226216694462246023586069355315479940543437633210521502245160167639337180185247622290533645558277480010544871327303843091493786201522830329520497629780100552762416355795318112571670 (-94003403765245840938860379/24903500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1082807924762760659119309961494660746623283582510625218506166262200386572049856543580123051673373098723443444128129550860193050917289366187103478307594353207430393402939874454565506122516328757460875540191080050334672589743496555278207967471755542 (-2912296438660713393848397009/772008500000000000000000000:ℚ) true)))

private theorem packedTree85OK : packedTree85.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree86 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree84 packedTree85

private theorem packedTree86OK : packedTree86.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree84OK,packedTree85OK⟩

private def packedTree87 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree83 packedTree86

private theorem packedTree87OK : packedTree87.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree83OK,packedTree86OK⟩

private def packedTree88 : ClippedChartTree 975 29 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2357540813336826257561606575492486067090180698914572865069291244164214480522960572289779991642452317154467461272568381591375747018865461235747839355773828979104475910622202815632745104142332644794053245657655390314548987498557274474689898050175251 (-1457850954426137289005734743/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1469917288674433905762219477365061497701356534570810068345030993093212568274955793915182002685345706401314782269752318320875193602601650963005210746004746818903427213217696697136136116616809972845179866936490362712706702560978599707350850116145427 (-1458896249552588709485726577/386004250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2641479975109049458422111006422387878082113223278693396858369570846236273364001130139983571604710873076534107779787870916533455198022299582044467500985790570354123334205270559345628566624455605214054467468029137199224489135699639005039339206631699 (-9078972149604686581599087/2412526562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486768272788919112044579689785669810356927435064253235361210541889522552930029611771644496926811482463241595120625528450662160365786569880454037780181636078133083344782069536705421562661910724614104569483883048977061063484630603332674361464766739 (-2913380607464459005546926201/772008500000000000000000000:ℚ) true)))

private theorem packedTree88OK : packedTree88.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree89 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 1027926493362835053946290780403739842734697906839686101483522947369202549911042592074163839689965384586437210061140473857678957132274960693695623950920016474471142564327779354483482774303428690641381555090137843127536076319829513176855845494907010 (-116257173781507813439560149/30880340000000000000000000:ℚ) true)

private theorem packedTree89OK : packedTree89.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree90 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree88 packedTree89

private theorem packedTree90OK : packedTree90.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree88OK,packedTree89OK⟩

private def packedTree91 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2057254415102975878844788923391194540810060759100939309221812301468378610367413160459139759840546800507027515056715439606242554179213320154348436650598724302321016630591534948547911002185931140559606855359865148818777165011274211680779567291466003 (-365385497605447889358476919/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1444900174821905826616559237720862599937957731811103018616907008083576592843496210604104256545010895072867462693872293157702179273974065926117552807740316889659826642509239890237211944558748929285056772501561122783800940657576947536873276697674003 (-2921589898803338620680194163/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 937077661877298912136979024020805454086863171374291894647653840888296024945901306238116117733612518877677116469275324017653950491842892137020321252768927287582069222360810596901239837202821211984038597070884677317324690165278518682641829950496897 (-36507469712990476067304531/9650106250000000000000000:ℚ) true))

private theorem packedTree91OK : packedTree91.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree92 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree90 packedTree91

private theorem packedTree92OK : packedTree92.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree90OK,packedTree91OK⟩

private def packedTree93 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1372618716040968354911169319992180834938810932984431492491553599046073468415322646990705089850448285319200821558396156385626585248930457002160950670327411042304640265338760298662139275731308866058885395576185704148210807922208001736389860981489941 (-182203343998357234313919153/48250531250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1252457579624737876718299973474066565558404206260225217994159056680811511500370453590733105450838532280601674035873985478330857783379455436573499106718920004520285206758381503429288248165793068170493434566318730455999392490258447332884501180301589 (-2906327254065931987167867651/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1318980947473569038123041519346210900223388025892035251333067105211900682531705324071689273919408611696709213883134228536158432028507237384616916137566466560819132303320720322340894082860471350063281467087644349938579787123048915788476856219275541 (-1455275338821696272094077079/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 792262453738092798632133379427945193362110395010567980207345343182803444611777615310595270605848281614726640360485970095354974693017276006249250363152173463244443120412623927558010172369020612735150161746695891805581266523737083372355659560321302 (-182039229629738925016543581/48250531250000000000000000:ℚ) true))

private theorem packedTree93OK : packedTree93.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree94 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1565035707104591934985055667810846606450238203336066807151701523603970168491460240834352712632269928915010536476096370698970738002343882507416564853593604812582070248925550411257644448687208675429267734205047808774945529228570516739034865998463253 (-2926577353589085928801681179/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1378699554499784427441518646326550275266709264696938040336610186596084819412908696739228182060247372145886751553597682062831656950021820603983324278388097313989203420177294217309869450346062522108532381411410641335603093274610684575428905415352597 (-365048006587915156240291299/96501062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1048018158538631747038563961497533178803987829516769624997700001913362918907219439134143653746912808596977192699766834776898114367130038809787002750023698914942816829336614091088074524341428770257132836967438920933543826970428876502219676092731669 (-583835423406346597491073449/154401700000000000000000000:ℚ) true))

private theorem packedTree94OK : packedTree94.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree95 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 899134992750604407576341927573877854623483404770841108842987330811228976733965492210199729363883199596377393075953005904408269534090785165205930856999908222953904922229259645924872703637520851021773754277055998628518189297581435692252552123920662 (-1461584343314403203563047237/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 430401812992764708612836795111333817805767298957300282837057015902940736877649801804858178238649147339041048972390681834000898553199217638856433159988429988286088247218308590310980603140793586958298557450648586644672910353165105296711285823172886 (-580034774991418410204813933/154401700000000000000000000:ℚ) true))

private theorem packedTree95OK : packedTree95.checkList model ((((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree96 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree94 packedTree95

private theorem packedTree96OK : packedTree96.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree94OK,packedTree95OK⟩

private def packedTree97 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree93 packedTree96

private theorem packedTree97OK : packedTree97.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree93OK,packedTree96OK⟩

private def packedTree98 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree92 packedTree97

private theorem packedTree98OK : packedTree98.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree92OK,packedTree97OK⟩

private def packedTree99 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree87 packedTree98

private theorem packedTree99OK : packedTree99.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree87OK,packedTree98OK⟩

private def packedTree100 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2860325302767284863053017712385710107767947957659992548345118336864354718626011982510261313620253657433030193806082768693872313591183570743818222632071022849520178136513178273058129799855409085965643636974352786991485205584368322033996365435908379 (-2921864903117498390077822659/772008500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2831446496915520968799984187521288013147487723660827072716660879908365181711653775457102759057931922725589287244264112315375082173953647006375516419037237577915664084542049375500311555649185975048976002395359019708162017765279191002509092373025043 (-2914419396891700492169108271/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2381349063057148845973720925724146731780543964071682217813980285419021916793379786562767305899050489931857295610730709966714744736048666308380793530638415346451693928347451595217071321626333969996904843936650646727718580017276772348808825071100181 (-581588482876168083782828109/154401700000000000000000000:ℚ) true)))

private theorem packedTree100OK : packedTree100.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree101 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2505907520569482410001184812111770037384376039957566041368972424070077235819018033256404666393391375917754875662317338235929591019237745930616070163827196005164254076626939675657735561626147027758209254391675177238208762181082486472852747853807746 (-28921734641811199005663/7720085000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2568969511707433121766840397168624935763330075437631221408772704839828511515401723694021930065359391312906544672640309219243151356281439778116190284531941802578043456391561126759922691368901269630614260390229137876479402308650038494467796518740097 (-2894178675823298129481912219/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2377687255209311479594380347900901929638452119645904299594560320614290161710275264779479526994171259341729757983857568749887910611963136771374358164015607975544519225712712860551922165465135991357905523716557545550664435065476171361930682788131094 (-29180780247642177552891/7720085000000000000000:ℚ) true)))

private theorem packedTree101OK : packedTree101.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree102 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree100 packedTree101

private theorem packedTree102OK : packedTree102.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree100OK,packedTree101OK⟩

private def packedTree103 : ClippedChartTree 975 29 4 :=
  .split 0 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1998323519375507164438405992532466216012756276041457595644805218138933317741197834043678699130232740198762584098947556177615257563052796500873628364987681729150387313300926790780579623743076653207641173243971030130494782453062400815286510972350739 (-2925069623090591254172700063/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1391593332517669485129661461506086105033127668036573112253230094904546955560266819041318905375202616465314770019105921477584634502503278924600498158187887321113867255506322684031362785739713286244502594803462164748153426353241033161640435674103938 (-1433724647317665917215031511/386004250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1510682559566883800316249885731653907707147487061773757470717130854277070431634757047678398999484280153003936970608980155623780160911653361738266495330743461330320269101519957526312688685624863824778430352118143976903703321529696653532714170028301 (-581096019606490139270534121/154401700000000000000000000:ℚ) true))

private theorem packedTree103OK : packedTree103.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree104 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2088305691313289131361561883970704422983620450608528620203835778395191725013944439549858492774654732490552213517550965383411818284832379232925627768261742722176634863323194427073432198659411684612232636699452434501197410330837540150372176007119123 (-182055858996209450106853377/48250531250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1916291834630885328392292755418176021464105121580361377721519121706468818276357334834427259433445783443492728689914085048610662645182783385100976943050899789972101468989553594015347731284053946651449950896378995740104745520885378043212915104350483 (-729014354174861819340813969/193002125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1449033822831663781869395337582024004866728152786604962363054765055585603249258316679240511489613034517510795901632135103437128594800751034042110480013125326118391204993748133050592098386511258320849169891235117223115476522352136170924529694896257 (-582896932766887653105564051/154401700000000000000000000:ℚ) true))

private theorem packedTree104OK : packedTree104.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree105 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1449534861603659361404078646323109453747090127068029206847154963439154392574111346593642074384784694092574393606057858525140742960063801267282838961422069921298457318720219708838426286187296309035025240928822927021502252060750548654798090095292693 (-365604516325328841365226093/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1486692189702363014502547849753269317112636296784317368820459566420840997843057472217078448049901085402359827360531849204137702530130618856695992377474685246192043529173881699954454359644240778369251031968265791086280714444939997298549789050626325 (-1419890270418823414897659/376957275390625000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1087772782446667183186328640008770385760695493256985047069333963814398054708276597744366907757803082350238946212861489575706710735843563286779908839144499252661743619716103850905416777069129760240862212411587015284166781608133241681258374709219606 (-2926834584903223293878978139/772008500000000000000000000:ℚ) true))

private theorem packedTree105OK : packedTree105.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree106 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree104 packedTree105

private theorem packedTree106OK : packedTree106.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree104OK,packedTree105OK⟩

private def packedTree107 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree103 packedTree106

private theorem packedTree107OK : packedTree107.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree103OK,packedTree106OK⟩

private def packedTree108 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree102 packedTree107

private theorem packedTree108OK : packedTree108.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree102OK,packedTree107OK⟩

private def packedTree109 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree99 packedTree108

private theorem packedTree109OK : packedTree109.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree99OK,packedTree108OK⟩

private def packedTree110 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3041177013501048697255319040211224966196451578766166765898479289940300001982956231796472753296925430424139752520786139831157379424004023743294765597804299298142854030488804264243069469930853295897748855646703487569890805027915760711095232731308161 (-2900492447596969382938668663/772008500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2692655006314617604575985233885960244861391578001118917812986302157179540115636118187919740249940700189852871799418849108454127151689425794352712652618883639896907649257955144069411092478237865956764222161033416821869177683481382033811883927114003 (-180654299679101253626953929/48250531250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2176005266466652788631251053458878463052672721394354032539856901884832313203303019721481662740893390611524406077498838681810472345021179392056479392094174198762694217297056349238148991876407423408017181401145713993704724851449674475306543908565121 (-717212264134350214644935163/193002125000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2365666309861917929823197086155119075293789056429806111267932885219281119625269031932760298675609433146195985717203505585678236458365753024296189222924867674830974193648792772906440975988704524818581130246862613727533760851027426789634533727768844 (-2915817232837989557013868479/772008500000000000000000000:ℚ) true))

private theorem packedTree110OK : packedTree110.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree111 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2663395785030072697269405731470610040403079183745171733229256585684903847165184122741868352823684337959625120640502507418505223157104919217317501776107448418027206306469064325005624220492823473795477276837542815434768726309592605108868888185020545 (-2896240505410540963465836639/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1516934812881100818944258341297028517942981744378894466195469143343298473090734459450328434365616478010142695469250712432159813263826400156634047275532860581396618355388529757682793450807496827445943821282794148193573479384934254944548377199759637 (-45501676866371719343860233/12062632812500000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2174599227063913680346316801417664980419487588603611845627193697981924905190694439082725376559317017046197428040843909013881113727896654380375864190254399659009272057763849259295568675244205925055888186427052832043285928225566762999172033563033729 (-2905728702726018430752722133/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 541844286115623010996054398087349057690249293053527576589156026149777086718637363339456290113860837293683317176774262144215897983466062446387501084466579138745749804262004101456345086326083054563593877285770960265011580984551379949187246874677526 (-58131011177825521236723/15440170000000000000000:ℚ) true)))

private theorem packedTree111OK : packedTree111.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree112 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 2171033923096833388128444818943163718553337775683419730646981408929507040952604710931215402100152924890277381531601689982562250797865301593524586635668971118954878022704898469901046633743431028578417754150422035712999493842555472126556887969501313 (-45602898792788377795721853/12062632812500000000000000:ℚ) true)

private theorem packedTree112OK : packedTree112.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree113 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree111 packedTree112

private theorem packedTree113OK : packedTree113.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree111OK,packedTree112OK⟩

private def packedTree114 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree110 packedTree113

private theorem packedTree114OK : packedTree114.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree110OK,packedTree113OK⟩

private def packedTree115 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2515846951442699224375432237201989158434674883690284873468644124668411036133716279769367965047650916969044568179354760319865748190042011819712314456024737151986604838728897997827176918910548255777986808638164858377801739331357251418034956464791681 (-2891144354656428332461056171/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2359869982034548843109189911857128518695018606468099676022367117788318700285176177091379146915298246382708867295134052299732123530450839803238367884329603495434749970741866385943431572410845773370113833157653819958455043490418010645091667898986625 (-574358843267321561914708839/154401700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1966273447534556255371345897698784030685282070322564574342707865826040106928784210643776832793668430248363117475804692525957840409302316882922279043807069732271883825411605027677986924129167050316070838143826456077925622804114533934629601007259777 (-28384658698523995545171861/7720085000000000000000000:ℚ) true))

private theorem packedTree115OK : packedTree115.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree116 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1898156632611717814811431304690844534462548671488621021802895757576875664472716435207249587257506879269803830683678465068657049939402886813504826582014671271134205473339515182954467068196639080547013899779080293988592070237918370530504421043159317 (-583073274339831893841688839/154401700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1594089834851463707651785604670774971417421662058211822865354592067017787587396072698324682901628572001606192504941494337797110648662029032821027312512146248983236993297921571425104720370200911007087106622055663181950123041359608527753095297360150 (-2921292568348160552905772121/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1381346131103284569445408433106982076336852438757013213355397406292153192487024592692720476532271803875436982619121403258271858012295788915972825603766468803435935960206225615404506333903328277723502961394779931290718790719271945068033378474147969 (-358388224553403984762806889/96501062500000000000000000:ℚ) true))

private theorem packedTree116OK : packedTree116.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree117 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree115 packedTree116

private theorem packedTree117OK : packedTree117.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree115OK,packedTree116OK⟩

private def packedTree118 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree114 packedTree117

private theorem packedTree118OK : packedTree118.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree114OK,packedTree117OK⟩

private def packedTree119 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2186810419198095287642791896230809812151373191600174246291300458742691001809992568312794841083122506412703619856744671479720087368470603733740664875540590890885016489115927171665106970544958191380255068097451929629900203475164831486972829629587585 (-2906998672360151344732425183/772008500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112657175834440698670627009827175585017785529224480144055788266084111279728241173599277774187345292138033892715484306372125958019191740546222694333210418968766407242775182003180585153666320256423546870403122583950845071283993777491746604899754113 (-360127050589160853464221173/96501062500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1906739330923294653787215058489418480063975526467045703584532432595748955470207661495344319213462057754821321907632501303525251157750749787563993598556537072722326123858450853096564780879521952811738632732211253271100193294061179821365999185928321 (-2841051422444022617087325183/772008500000000000000000000:ℚ) true))

private theorem packedTree119OK : packedTree119.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree120 : ClippedChartTree 975 29 4 :=
  .split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1409132398418379490370370828283811185069338127731985701083529657615428784382810768266305770084417009774899384539969575207469306389239376325072130232911213104358886372781005085461250925155712968601728720780930569938902646559271755436235606859026709 (-2919200586906958495469545431/772008500000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2128833778848607494246321396779617793327448265480239555695237594137727840690390076890375193538483836189799340606688448658795621144006217703388623763223829291857681823243158478437686554218721881478416757150115624768823825315759162032787247103451413 (-1456727406732111551084976357/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1776348158020457001813722479326130465460963270066164407074776538752171930846587754551465721462075053589632430764542989122754391302726765891896937374331762398707528165413018233268216313129273662107894778888142568826713805432599946360793579753853205 (-362272245284490984055309281/96501062500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 916979328687069458876432600850668328257847963307362472959342055788545331345362988485537633242448947294394709412157072761402314040331602065135723598587282288581355423128886986819921201720816349973341761502875360949048363654541351996071246003536150 (-731841575152460493633645063/193002125000000000000000000:ℚ) true))

private theorem packedTree120OK : packedTree120.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree121 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 1423595295676364778388530233128499402868118349872344711311958073237335540887458615092847470881676702039782871189328919142847932575957804711750850319478816219000025683926232997778410993128728173249615249001851810968678426169590994682504104742596737 (-2867560579857522348110416029/772008500000000000000000000:ℚ) true)

private theorem packedTree121OK : packedTree121.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree122 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree120 packedTree121

private theorem packedTree122OK : packedTree122.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree120OK,packedTree121OK⟩

private def packedTree123 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree119 packedTree122

private theorem packedTree123OK : packedTree123.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree119OK,packedTree122OK⟩

private def packedTree124 : ClippedChartTree 975 29 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2727312949019040688094036329965910263475348035919613351995549372613241537461726642728123490787023755090654531813758696304708736602046520360285627592231889895795322608081550042589156769442211565342192193966072607012814984812146645195748738366808193 (-722270490899509498212834783/193002125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1747158247620309612587962742088614759615367880789263094439332315055734969252121209182189855886845832831818457787252467180530051928695772747380020247440321500618181198214186135430279556731408725252504046326722340954441057325655885697115435542974739 (-2901641526382928690865281217/772008500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1865836688514754487920411086934119918538532193638005908010893887931776035525572277834464131607897877185569614406905105419698108052835058245919469529902452104650339260124365394236344339866574480906183402750630621377615754646668304826471080732430465 (-145529163468091375447974099/38600425000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2142945433236953932204875538330208320185579917142446615837018067961303490005048783275527792020824365886757353102163471936091951157404851429968012141273758320650127262800397078734766239067979181528312731740017589272755009664007610891943927073104001 (-359835562154275835342368041/96501062500000000000000000:ℚ) true))

private theorem packedTree124OK : packedTree124.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree125 : ClippedChartTree 975 29 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1906685283540684323962031723416761841882217578062544572205303543154916316194803701955384020700182994576166552045242077038121084283927784984362628908738983072726094868363307344144094559651911537941581618991326500947186300042585253879645482056675605 (-364843038823395019331119707/96501062500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1472706211757916991090877762677431764989376841535539665191349640394037445181851396799114865111258644276534462320755948936359100734792431246883868231956387835345083417419253093068938588662699260365428251710920305149059264229987074792421723790315798 (-72862695506247076707506667/19300212500000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1156613050888542353138135976754552110499833880899928100933467208935761055823413210074403235757837866186927883107999939911623066937825085369684103290977655404482329249125875712132065124356548053097361981413180546840616169854232261593837886451212565 (-1455142148257261157625314133/386004250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 735801796888692476293920592250217511078096775179437462362229910911033352874828177760396057391001233691637783416646427841982932683089235979403356808616985009086192312058404107624444665819425238366005882792935532656902830450211451488989011292995862 (-57754618482053358759393/15440170000000000000000:ℚ) true)))

private theorem packedTree125OK : packedTree125.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree126 : ClippedChartTree 975 29 4 :=
  .leaf (decodeClippedLeaf 16 358593705095767807707457637898752265591242667598083386035571172933350801858268703951421116873822849783525236269510479301653472633341534008638739643226177528576599373425452698723521073726225819154472103763832173252169555129322884911427066676744461 (-2911957395297506503851814197/772008500000000000000000000:ℚ) true)

private theorem packedTree126OK : packedTree126.checkList model (((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree127 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree125 packedTree126

private theorem packedTree127OK : packedTree127.checkList model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree125OK,packedTree126OK⟩

private def packedTree128 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree124 packedTree127

private theorem packedTree128OK : packedTree128.checkList model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree124OK,packedTree127OK⟩

private def packedTree129 : ClippedChartTree 975 29 4 :=
  .split 1 true packedTree123 packedTree128

private theorem packedTree129OK : packedTree129.checkList model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree123OK,packedTree128OK⟩

private def packedTree130 : ClippedChartTree 975 29 4 :=
  .split 1 false packedTree118 packedTree129

private theorem packedTree130OK : packedTree130.checkList model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree118OK,packedTree129OK⟩

private def packedTree131 : ClippedChartTree 975 29 4 :=
  .split 2 true packedTree109 packedTree130

private theorem packedTree131OK : packedTree131.checkList model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree109OK,packedTree130OK⟩

private def packedTree132 : ClippedChartTree 975 29 4 :=
  .split 0 true packedTree80 packedTree131

private theorem packedTree132OK : packedTree132.checkList model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree80OK,packedTree131OK⟩

private def packedTree133 : ClippedChartTree 975 29 4 :=
  .split 2 false packedTree49 packedTree132

private theorem packedTree133OK : packedTree133.checkList model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree132OK⟩

private def packedTree134 : ClippedChartTree 975 29 4 :=
  .split 0 false packedTree30 packedTree133

private theorem packedTree134OK : packedTree134.checkList model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree133OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree134 from rfl]
  apply ClippedChartTree.check_of_checkList
  exact packedTree134OK

private theorem numeric310Signed330TailsG0S3Grouped4Support16Fast (p : ℝ) (hL : (49807/16000 : ℝ)≤p) (hU : p≤(99813/32000 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(49807/16000 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (49807/16000:ℚ) (99813/32000:ℚ) (99813/67813:ℚ) supportGrid310SharedP99813D32000N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP99813D32000N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Signed330TailsG0S3Grouped4Support16Fast (p K : ℝ) (hL : (49807/16000 : ℝ)≤p) (hU : p≤(99813/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X model.core.signs 0 0≤signedPair X model.core.signs 0 1) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1850560013673/772008500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((174800353073/154401700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(2498807883083/2000000000000 : ℝ) := by
    change (1:ℝ)+(((498807883083/2000000000000:ℚ):ℚ):ℝ)=(2498807883083/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(14232147148871/10000000000000 : ℝ) := by
    change (1:ℝ)+(((498807883083/2000000000000:ℚ):ℚ):ℝ)+(((108631733341/625000000000:ℚ):ℚ):ℝ)=(14232147148871/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (49807/16000 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2498807883083/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(49807/16000:ℚ)) ⟨2498807883083, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14232147148871/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(49807/16000:ℚ)) ⟨14232147148871, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Signed330TailsG0S3Grouped4Support16Fast p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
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
  (∀ (p K : ℝ) (hL : (49807/16000 : ℝ)≤p) (hU : p≤(99813/32000 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p ((174800353073/154401700000:ℚ):ℝ) ((1850560013673/772008500000:ℚ):ℝ)
      ((877/1250:ℚ):ℝ) X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (hEscape : (1/4 : ℝ)*signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 0≤signedPair X ![![true,true,true],![true,true,false],![true,true,true]] 0 1),
False) :=
  @HlawkaSchatten.MiddlePrimal.physical310Signed330TailsG0S3Grouped4Support16Fast

#print axioms solution
