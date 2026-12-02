-- Prove2me | solution 1 for Hlawka310.positive_310_box_0_off10_min
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T18:57:28.366985+00:00
-- url     : https://prove2.me/submissions/536f50b1-cf8d-4383-8ab9-7ea999ee0b5c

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
import Theorems.hex_c1.hex_a4.Thm_Hlawka310_positive_310_box_0_off10_min_middle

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def positive310Order (cyclic : Bool) : Fin 3 → Fin 3 → Fin 3 :=
  if cyclic then ![![0,1,2],![1,2,0],![2,0,1]]
  else ![![0,1,2],![1,0,2],![2,0,1]]







end HlawkaSchatten.MiddlePrimal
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



@[simp] private theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]


@[simp] private theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl












end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

private theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩



































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private def offMeanForm : FrameForm :=
  fun t => (1/6:ℚ)*(coordForm 0 1+coordForm 0 2+
    coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1) t

private theorem dot_offMean (p : ℝ) (X : Matrix3) :
    dotForm offMeanForm (chartPoint p X)=averageOffDiagonal X := by
  let entries := coordForm 0 1+coordForm 0 2+coordForm 1 0+coordForm 1 2+coordForm 2 0+coordForm 2 1
  change dotForm (fun t => (1/6:ℚ)*entries t) (chartPoint p X)=_
  rw [dot_mul_const (1/6:ℚ) entries]
  dsimp only [entries]
  simp only [dot_add,dot_coord,Rat.cast_div,Rat.cast_ofNat]
  unfold averageOffDiagonal
  norm_num <;> ring

private def relative310Escape (a b : ℚ) (i j : Fin 3) : Row 16 :=
  asRow ((fun t => a*coordForm i j t)+(fun t => b*offMeanForm t))

private theorem relative310Escape.sound {p : ℝ} {X : Matrix3} (a b : ℚ) (i j : Fin 3)
    (bound : (a:ℝ)*X i j+(b:ℝ)*averageOffDiagonal X≤0) :
    (relative310Escape a b i j).eval (chartPoint p X)≤(relative310Escape a b i j).bound := by
  simpa only [relative310Escape,asRow_eval,asRow_bound,dot_add,dot_mul_const,dot_coord,dot_offMean,
    Rat.cast_zero] using bound




end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP25D8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10230621873470, 10230621873473), (10462919516934, 10462919516937), (10696879439305, 10696879439308),
  (10932488458581, 10932488458584), (11169733690306, 11169733690309), (11408602536622, 11408602536625), (11649082675876, 11649082675879),
  (11891162052746, 11891162052749), (12134828868853, 12134828868856), (12380071573829, 12380071573832), (12626878856810, 12626878856813),
  (12875239638332, 12875239638335), (13125143062605, 13125143062608), (13376578490144, 13376578490147), (13629535490730, 13629535490733),
  (13884003836689, 13884003836692), (14139973496469, 14139973496472), (14397434628498, 14397434628501), (14656377575305, 14656377575308),
  (14916792857893, 14916792857896), (15178671170351, 15178671170354), (15442003374686, 15442003374689), (15706780495871, 15706780495874),
  (15972993717095, 15972993717098), (16240634375199, 16240634375202), (16509693956304, 16509693956307), (16780164091596, 16780164091599),
  (17052036553289, 17052036553292), (17325303250736, 17325303250739), (17599956226686, 17599956226689), (17875987653691, 17875987653694),
  (18153389830635, 18153389830638), (18432155179402, 18432155179405), (18712276241657, 18712276241660), (18993745675749, 18993745675752),
  (19276556253721, 19276556253724), (19560700858429, 19560700858432), (19846172480757, 19846172480760), (20132964216934, 20132964216937),
  (20421069265943, 20421069265946), (20710480927011, 20710480927014), (21001192597192, 21001192597195), (21293197769026, 21293197769029),
  (21586490028278, 21586490028281), (21881063051749, 21881063051752), (22176910605158, 22176910605161), (22474026541092, 22474026541095),
  (22772404797026, 22772404797029), (23072039393399, 23072039393402), (23372924431751, 23372924431754), (23675054092926, 23675054092929),
  (23978422635315, 23978422635318), (24283024393171, 24283024393174), (24588853774960, 24588853774963), (24895905261766, 24895905261769),
  (25204173405748, 25204173405751), (25513652828638, 25513652828641), (25824338220281, 25824338220284), (26136224337224, 26136224337227),
  (26449306001338, 26449306001341), (26763578098485, 26763578098488), (27079035577221, 27079035577224), (27395673447532, 27395673447535),
  (27713486779612, 27713486779615)
]

private def supportGrid310SharedP25D8N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP25D8N64[i.val]!⟩

private theorem supportGridValid310SharedP25D8N64 : supportGrid310SharedP25D8N64.Valid (25/17:ℚ) (25/17:ℚ) := by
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

private def supportWords_packet0 : Array ℕ := #[973532809188175832673837030373977092010084397056859576511995626436143594371472700746444459199807042370496661404861123616655957333373235255247670389429650519265732862938242344429287219230453504385537424227195905667018776331077650027028145022441152500040249466821712254433699551071116876304143402800601326911373438968474974505897489006869837797426151730817034266604768111152186813584695153480123766503186905261107247,
  401495781810826084952088047033957297149450256599716851823911149432326452650972491865953744532930365106338030729590866250238971154776407279484353454756568989141999335549923411960934493988162163134705782595912350099672794449380804182368649317333008520321106138000550363930854230156516709147701469018888770670621925269932319417743009506751078119113597104440545629287773933458637213097297780552268986992280903746737464,
  979036095520310649288900355255980311963924797529200855802641881386629324830282972131455851867459329324382164100668576015993902717046824652825249069157320407597347636808225751774620747131413825348306537562564687755711332829112554562776519461689773290784236963979735106199644266390383408954855335017303834409603070182930650146201153713734516364571353692476614145443128020296812440279230936380897877100261576229991716,
  972966010592930976833430709411889603984582893135245518998263203281334891571843073706835262526222654672120384254287886735804656928054824438986781402030634012674971702284470936675403779416536134263489498030388780461947112948494625676164577162902201428656003295780906751236076781024310017499627943664115039078017107778255135418219754814253043837327099680850663329482745346435605370756481948227871541357945230105511730,
  999618522952466519308558512654034289701396710142560503667421221016111001024310841240745935231650373879053915551300060194027676727969805115529412562312883999112176896155323443393674356416995614580539028749611245283917069036828412603597760997993646531503013963144926641589089087456558574887770214777691460683855934498514267035363501855427330903950850927312099805917716348758172328757112267528492012613954619122364897,
  975859942176222270510340164168068203515170734367120235699328707399006125967829728175994976189102382905611054496589696833685595474216477210405017088333065059001534921186471243095812827571273308099574721000979113122028677339714791065070035852171814570324159161219129124159066291748120523138289875649879643807626801480229812669670826726563918555423524858993517554835185375411939805951183933990860096416963415206537822,
  977267645252311101984338014375678331741700395045218185739146400052495699418549701302810813970523522845810016136838806356694731877179206015817696770616222795479168123179541501302608472798981562229220681824530193786235955864142498350969565838352656554758607465935242908225483692329865292811427025437690548378278761633495657905873760117872368386956837941916770535670918552032017703761778206120016235514111655165351336,
  869805065651495871979048698684737121595247914955883883998055397472112905681563941947278822570688154452629629091417880568514557752002451122280008582815132582257834571710536882548290635645141607471462723072476962563681541453835265091511747602624096503340971466752935908161992688909901837719639722318401892140746892117049890293192240912064151346210235341024162028065346596404083473312746091267531002801443118337298340,
  978304998429362711721923892135461206878565679275017396851937499625497467580098634994997172313843226873787338141279245886673175222306635472374554574649607440924353908945445123870348465466686202311452874162077758014659823947457740242970222336065348576179381710603285075156608192795474929985104552058112046311070118691516967492428420377368419054887020453189557476243744950475809513754455258795998002357131153778983134,
  973407165296243536668773004078780714482708099151998416760587826697732236288775068410478809406918820224944218668082406898770818262089122716659929944102514999655958670817185722557126262409468374252170115699709108098698826711283764330101593339477427648256944856239892874786363494181965874617646646091268735886353858997783309781750197297478869702676917068008052196906132114531303999995385814639683800177649587414056590,
  418127532756753324777618926672935892248441206920117518411008655898766351197280772381619948229537929886746345172909914340665845371351894818406197499241280927355276567979192438021645095108279487145769448219776467471869655760285275879197063379056979023878979563954312661774123498560148917620849965848832935368404070394225204834339750182878392048739896447687111352383308230364510261120142915342089682384234971596344346,
  871970212265249745680484378317137499919530660807566681815501679555429157223324464977856946217573504761268299447112360177963988779638967358036145271893142410993555491290481548473573763384189591207662867589272656103746265933839394676007864469371664600004157443828014303742920318336136488569962372894665288031406367990437203162733599122251286619333375289120336400490201901642974294147901019995826712929987243698796671,
  973850109792345997152196909840584502045366561114077061501658551507857885790341769982112536206970860343554446699349540844649363881160215591066209081186228867413066569722442222584360951629501829545894628417102150828030554099365219408076765511425272690394032092218728670904806658409990336740892551057879232551062742249885993001424672923874152067728413192407605614538587519858194057701153441839508714126823664214937852,
  978795786458161311432385471034798044840859412464241704030078219790307179954992451407897892876926818925503920942771520861883398755368069632854836097405743128081198398086385186253611196865850289579239869985110020314850844971690648094602180302257521373341128362538328594308846220956316979703423697577008510805213027390713561054150780350664331046998377676270657086423307729582559971097693422039417474204041793484220574,
  413993145561100561738952121805619203930017665017379393541388757718392374883346085512456775382353219916755559129144798757137933803350244752180389705758578192629229147763135468857215775068961896534600665951277248791225358416189857072998759992619487153534492423579363998813497633314929594442037407913068030260274504798043039460037459940760701493225472138821273450785041356203545005315921677886509105645705248437575634,
  981505958206231841793352102306179103457360811777826376749113500210000368309240760443991192019398694795007434442743469768388109676623598976553180715960716428361528974492773250394255222296083201990451468459840710124681165704512503324028547135858847754941359659157335068644546551384261781930146390074391398631092457943077514918918836137860696081679162641494062279129581021095620729064165961511745574261365703258256479,
  980722643285519493968949063000078200740783800504131584850744221574183097008731230848985117292198445010447450468648051297701384101322692905306487949866601916942892326078626673771759276165611155370994321481918678426630120835550126169149983740261275156050447314195037424887787947929245292303179146526167046623105646198511960571762225698620530655285117451653474665101032637470118455863364488330579918501806631853087215,
  416726221233637659381742149927327220407978573029585601572346388925821280340775579843607370920245164004062863427501434103769747708455485571072408420514748131663957432295432650748975017241367511369832793697080687304731252613831414787829404232350903042366040594290942747698954346833541314565976889810513151892488203887578936182642201007292570209950668369557169688530911330179120536237659139266309913467028852893527049,
  420906004650004650624826777458151819622193224961481002504737160775880039656569076193773923763521085958383795235208017064712412686625708331096934670229249305058678058067269302443925693896662468436137714580112926810199684061821207803335482563446020775250454704832225895374738015386237498249382007764619252704383113139619616394741330450374243238762188592302115705216600824025301220440869617663836483298835331992104074,
  865177021320194716042136948953807845700264791185299785706180126604760566488443973238876147730582330162619307688499951881454566221401841239779512790741045599722187007409911222963796021533643336474138542475314554607658286752607760568695162887584029711862583480357891869643092432698747786776555607303530973340859833880896856606127204863051805489897877925718741473227426401262973719931959463519448358183718316522939800,
  987275488390424199071893147681316004191809137014996525352309974657238642781085346794719156096399386572866228619647238046757823295314303177555180526998787860095083096845194279053013831425929437211583425205260198385661246237729417612683622840027571565308676384269443393505225964120503614236546559428250221172768651067792238628218120592142833875724331714858378657519600783270115645368902100576461642084947424770000694,
  417990748110417103457587374579925203591504071590569133596353935759473559850331228867102585749219905639202232518280232386272267212961072535812326254785903285910374414515581179353585493345826455510737720146364348465811043418073098040580298321792089740558256480074925385122279107071174555368696966049968543284668420806052988145107794148076932435111582208142906140254102201028569697059152973291099491155497778886591749,
  983236257746776671218165567537513449741907968954553525778478345308038306823522833427175606292281459640465745820163242003724511071858161978211855225627226702949488929077198408550875996138379054794339886893642134218012187669319696780058647978563561209875377901127416655162721249236522807729179939935976262833743268743194172121153156843259833514660304144999747243366048315389111584407864942820372463308230868163522432,
  973295451252179677701476794097231739306150216905606005942696654458944988243862830562844690258150235809631507541005567353547507040350051199458983095438103614159363413244050147508521508126259492091770218015217049062841058427196144430745027033172169098336321238523175233370894483628232318149754788234032827764889972597570608977721386166624707851712163242429006285042529447945722190399521700758732527249649398487554173,
  976185954599411315733604323473671516551564448855523078782560771562641536329093203223678378992307156510523355193515095471450672600102074195825232481405830654353247393569241776078785382340939575223624138328570376605853692565813213478675455915586588382325947394250678535106641288484605041185798679394917266406574633560692297661463618329761929791998358003358466975372896158703193425619974273319270218622984391858387332,
  418681865669447932629564815860734270576088149175046853520257206248076308061437657966706807502881195540180944183024749886199807637123166676783664775443354963927419837703499299502698108640578552640029377123176599363417093206258742271835225272143615565535060781265162533117532212857730545628237925624683998205114849392751372881031478579507425920756697982551553199694649211277815548117578064615641150046792457903662065,
  991157369034620217711315186704700791055653515939180829547168733278416115057752491412522146062503541155370491653199953647172749209559192090950765536908503204651957524593378535153503182129795198572034813288757993768873257065643353002393031674756832269371138767173675530380792609393145077628076374282009236211078267427729932057275318231797972742320687062388792175279015975501071652072729160389251099313188227053775438,
  991150156295844010127228270314252345553703417606383329791975196540064498116421456429028053104216352736414934887695617835974532279471487412620900521950068831368624178971743992383077767593905943325049219186350519211076839185805203636141527093240548341784431751269687175621610113598167227068236907098432001086351833437748485539047949129043612015362508442129992720970102627086433420599324756509092625106615861819126910,
  958384415721699255684409796378182963240881550601562042958713322408207704378257062297090664133767352051925064242074331641654902632669686735362789255609955845417479190797580194072637282690504503127763552771071404839229654236579524759833808807711411539369802040967868048892761320304533801059874639713485286355744563297361920882095641650120204191775820577098149589572986631796965196306914921055223928661430043159739434,
  1914541959594658400199895618133625799906648744979623100595590107288582446366168911175645485272642469468007394874981204768088054389096064420232295467712227649867888826507804906355476346909611185657589653100809550702524841673343057743850553207559756292157404854515696025534174864309738953630196576234014850310495702984236221929699431487405]

private def model_packet0 : ClippedChartReplay 64 477 51 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP25D8N64 (by decide) (25/17:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9979444210929/10000000000000:ℚ),(12836081179/625000000000:ℚ),(594570649/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1278692553/312500000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(564673791/78125000000:ℚ),(-3323836721/625000000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996078858181/10000000000000:ℚ),(282372251/39062500000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(564673791/78125000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4970388027591/5000000000000:ℚ),(6431366607/156250000000:ℚ),(594570649/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(994078882843/1000000000000:ℚ),(6430568279/156250000000:ℚ),(591377337/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4987762835089/5000000000000:ℚ),(12836081179/625000000000:ℚ),(22565557/3125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(249804076297/250000000000:ℚ),(8433762317/625000000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9936879220279/10000000000000:ℚ),(6430568279/156250000000:ℚ),(281311593/39062500000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2491658443489/2500000000000:ℚ),(38522073469/1250000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1251278006917/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9984734871709/10000000000000:ℚ),(2547487313/156250000000:ℚ),(34767531/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(149203549/156250000000:ℚ),(596739411/625000000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(311609256147/312500000000:ℚ),(7742709627/312500000000:ℚ),(69460761/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4992139032657/5000000000000:ℚ),(203796013/12500000000:ℚ),(526638661/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9984734871709/10000000000000:ℚ),(2547487313/156250000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(9/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4993319666359/5000000000000:ℚ),(2252291737/156250000000:ℚ),(526638661/312500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9971040144937/10000000000000:ℚ),(7742596937/312500000000:ℚ),(263037989/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6960977/31250000000:ℚ),(69608753/312500000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(1247665841239/1250000000000:ℚ),(710652147/39062500000:ℚ),(32899363/19531250000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9971046118737/10000000000000:ℚ),(7741743537/312500000000:ℚ),(262611289/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(124988561043/125000000000:ℚ),(984726331/312500000000:ℚ),(69608753/312500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2492875498311/2500000000000:ℚ),(7741743537/312500000000:ℚ),(594570649/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(596173723/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1250149194201/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2495583977013/2500000000000:ℚ),(2547168821/156250000000:ℚ),(749421329/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(1993820416087/2000000000000:ℚ),(7741743537/312500000000:ℚ),(1497241729/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(2493125718999/2500000000000:ℚ),(6416026093/312500000000:ℚ),(1507134371/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1244020347717/1250000000000:ℚ),(2192989091/62500000000:ℚ),(69348071/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9951707861979/10000000000000:ℚ),(1096478633/31250000000:ℚ),(262611289/156250000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(992559375311/1000000000000:ℚ),(14760520973/312500000000:ℚ),(296603231/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6589959/3906250000:ℚ),(-387978197/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(124988561043/125000000000:ℚ),(6589959/3906250000:ℚ),(131784591/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1244020347717/1250000000000:ℚ),(2192989091/62500000000:ℚ),(594570649/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4988520548131/5000000000000:ℚ),(12836081179/625000000000:ℚ),(749421329/156250000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(992560838611/1000000000000:ℚ),(1844836481/39062500000:ℚ),(591377337/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4970388027591/5000000000000:ℚ),(6431366607/156250000000:ℚ),(5095556137/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9979439401707/10000000000000:ℚ),(12837684253/625000000000:ℚ),(34767531/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(5068207911/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(7162721591/125000000000:ℚ),(5109285123/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(-14149009067/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9933487554303/10000000000000:ℚ),(38522073469/1250000000000:ℚ),(9553606891/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2491637904883/2500000000000:ℚ),(38563150681/1250000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15842075729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(22855664897/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(22855664897/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15842075729/5000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43158373/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43158373/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22855664897/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22855664897/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15842075729/5000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(43158373/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43158373/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15842075729/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩],![⟨(15842075729/5000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15842075729/5000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(8991641669/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43158373/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(43158373/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(43158373/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(43158373/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(37004799/200000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩],![⟨(8991641669/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(8991641669/1000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(37004799/200000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(43158373/2000000000000:ℚ)⟩,⟨(11151516699/2000000000000:ℚ),(43158373/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(15864304617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(15864304617/10000000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269865632808782761834382581756560954086735591391098912429871699298616622377974619943767108595413364423367938441067684518625892846645188068602385801774874290077431257398301927269458150512743985503489170029409027011316514177363191188441397416853760 (-470765494491429447291/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3268508665824760626965954164700573350189072352275573096071711124198812700622430991417550683755280270384471042836730143846927573215623812864319240077616519832645328440207392115340370139950652655313814320757780187258751022617659441140277064105365633 (-1882280485765489859/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269732194379330977378682882550267928461536659694724589820664642823014535355164217868118051183656481145254428915087863290644545129977407792375496711372519174601598710244473445483314434759193417055121386861517170254504048373918272142423804595454081 (-941492555888682393/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269591306527504996105637598036012315483694901293418718485415206676487577988763062353067443897750627895453059024262110953137642803545931420488416176782624341133152876233554968640302492334426701713686464816117786371795220396904399067265674817417345 (-941451995683785861/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268619287142324848635446811287864343461289593469379783370913291014869894301241648091917703084827773460112745304666213590283999267626772643916969406160445794342903225938286914404536096934218774015265148951855858683977560318946122239070096485191809 (-470586058085009013/125000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269761731599514131853409127966374076572530152108565671325381319533836906355885352771380412073348864877891545397027632091183441271649917709787490368406382152635383510511696893208868235323473399457332515867939718685056224341285561420494841497944193 (-37660042915274739/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269141762538844508469042488864378019004694223683370317250000448157574776329999976648622024298431988018880787438870403157559818399730566575597187181178867741863076940374603737947264701697463308107504841905304185276255080612894336114540981845115009 (-470661273396481629/125000000000000000:ℚ) true))))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3267519611746458534028954750174837149905317038020756104446610927735363775115089425452881431746726342149144554886516152667584955111283013699022942102287065005428769791624412313066895913266872258958476797615006218451211475796937714918295076443340929 (-9408554712880413/2500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269722635155515115978214347331783440484187715497884138920546040044740846322287312594429546211095663857602922254013904055173183185757359970948917785596516682812022397528388255824000729880202197676934500362333489864350042102828227710856224517271681 (-470744899851305439/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268648824362507996121485154187707073964291481130253303130226825405648675142613595262180900587500461962700717194545718601933479517061660751917869105992786656617017703053412568817839938306996540115934104958277728943313532923208762874047869978275969 (-1882361238535962753/500000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269607742141204726506089162513091798338431069992411880304785734138137739277834060023483342570703553875913336840363034608395280060823400515201157371619638435069058919971425485977875839148969530557592039045714565543084496830740985720268037051506817 (-4707283633283349/1250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269056589073237211108274230435836771097536238314539412341067493209086038350428662667333738194963213858250700740202927941974111958250811315396530043667961415705618209292727521555134999098998169649079694425600350370400252586282338335021846995198081 (-1882596055989960051/500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3267912503659370500963614460104506341989215533722596274203958238972594457598993303985553836424511169261204983502941621379128638175152567487328750876881111754292148731626623703989703016308527496671663427829683345725543501939241668632819391176048771 (-470484301472492223/125000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 0 true
  (.split 2 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269809736094044883676959064295772062508129489818388956514574145724815030264869489749501867069361635812974498405567268130419247958905567454668877275768537150176444405891580733244800799469964325186918338630043638503792132326738895231091785194737795 (-941514879027441699/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269684632682633694741597115054385607027335590282800973795895654952202200996056349443789674115551671257470113261482234164328015119549988917486226442379749834408498140584106297034070961318982002564576144210731436728655705024968089692283091493539968 (-470739434003611501/125000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269831641563333485349671456818247230244727608478125923967739258940457012271086437674683379407461609619194242248622027110979193832721515645900556406892453155413785200122294317537821047169965345521690929238014615151527237517461226525594763967496468 (-117690150679345049273/31250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269872326870147314341658736975929061345948868054363291456398689398419633347304843928929526804817396774363380986605481797354982254129228171706316112044737249855403985087635989119461768311661219193487794778057075733187690455468554884281638657622292 (-1883065808076015127/500000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269871363133685671218016458812000841297401014563487117118559281551148953168053473182471782436680246066202557173442472631660711885590022233268527084270397664825480904202632324751653546276610405759368664794151035133410905685987208491071520805515392 (-1883065242903554573/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269879281400825261642020202385452492412731547165403711300225712662209074773120762431783226198576788104434064877874883019458666708727907777994546825498967103359078578098247247378347642388574039332006240229158875698348572864993045658657878630629657 (-941534894903380891/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269876077628265562549872540321031257929222132059153187370089669636096785222946053538024825574063814501179548477916901580393917225595653901979297021418366908206543191270849899268015021735050000824417601888944205433387792105150327272054647773102356 (-941533983955136307/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269481987556510058410644790902989020728804283532752898561851934236353563377867776845084215053071480640891337246351856823163564554194564261247219198135332257350016960103753052465025422985980890163998458936379700986439900795030115868582931316785280 (-1882841018954063643/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269878473945952600271993095262866676555400087010960584196829188760953572965943801324274615263549700146562284776584782425110996231471547306341056291083699830647192103194091483974519847118811947993101014097969295257693318446987260738269183942549632 (-941534677165678959/250000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3269615478079824547710421050251513222822756891847533136941306909819061194799353143810295752105378142420981202505294651306141715227738358062609172477193803964567159289442074790363774597242996446407062118750050171072343699043420938019891212070060317 (-1882917881515529567/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269598026635800554983568801960289577491495494059257319005894666062609965301630647813564645448436723261653791738837793759880891731944088941751101538207500146139892897107088555710520318607184352232638058082912815079184857566520595201840951563551005 (-941453916411162333/250000000000000000:ℚ) true)))
  (.split 2 false
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269864174180625220029178707563399358339994319182457839186431793417118480552544283579423565445688043443503965226614627257750261698370208212112729954799208452615183190056970317775812709716565725185598202265678492559373453703705529116176186976592000 (-376612224429274033/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269810986346750592208680616988770681851470257819231540261000726650305389842946029842187027051737418352552054978486810814223203070832491354465890858515863797901415623055943377435407051060452268827173075619028323421236346815030166644596282990022785 (-94151525367478041/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269100061401707595244210449739318654581417105597486767145485153963341763302375632913869435278877449393892215610620627415841959729673006372661552452353243328907687604239628364240558630777303535912004679459391281021102379423026307199465074490523776 (-1882621097178186707/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269090293802440837365614931079042018185292944997888468381969226660328620270528733479106490236068059824834998401177194466955569744237088983391350466891883695956985948161663242014132711212219583077385496226160024710073051948301917501651837910880385 (-376523090116080579/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268717093369650439905609577857486039727489855673120524444309918184785953952149547437699804098857192178619009713845595083148713529590129948702715006218793726887832128790823473385947632272706330934880569843677570754540721859691791905026950805057666 (-1882400542307710803/500000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269773114108526271251756939471866790563172646829148756573239279695563730969321315455715327698907338997664329149870412733846055705343422205583503511992482562788969770674992727649607727353696580097961430151800789832779577516408757779706064551223427 (-1883008692784505763/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269713596870326550637441835622204001170477275250983073114105272631558078687670873008987995346470843814877871382295008251604051949016882722139871428826248269876440865340830351124844808822081806079376800289912594196847602518425065895488478572503171 (-376594884443953589/100000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269850213025406981069006073814097285177449373412692842914171499436869098867908353764772266605041499304116789064450835386319683941739462230652330766941874018282331115660349890880903401247295489426810398628044865185115153853376406825987409612538132 (-188305309289831047/50000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269864017899037204314935293665978878894753002253343730146848843189297298647982927658985068232995850077729728730302599558732925128301699206834800458952619228540437078296342348070012812816776964773424463721764836143437688876516521221788005163454592 (-7355707113455147/1953125000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269873577122852785165447844900635641376098085798599674207709005734236715705266730663868162185421558864113381228612118151598532902485350995337768598727578983979541728344858293189329460919128620944402079219126986559210659986000064016698765720166529 (-29422915173588657/7812500000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269770379180731655899075375388872803843184045287190203557759497366354889312806197919327680458373580798771782393249676520281961992515421662914593059985931382184332564003733982982347696368326548955225607117811735779726106525332634960891968623640852 (-470751776054321787/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269806063476720204111917197360022415123606966127519958156851349487105417673800927622761012768149084468111984971585853726348818184600748465252960351607859701363825421107867098617578541558023109236241321104925254355551281203727850318821934846627969 (-235378456794168729/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269859850390016464492764444696302928136443467331893678959073005447236001847532324834454959526619713548444611818498065957144849464626034740153889619539223354296825260184332867756160576685536996141794593981080471771199605106385801923788496726556953 (-235382333061982573/62500000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3269238422701190145086020149590608469397401498084922970266563732762277670619412445767129566751074417383334406557090310311712012767170396611476136784837600758030609438734906138302413810385343455741939600506034185651535081447549415194768260916453505 (-1882700764918855663/500000000000000000:ℚ) true)))
  (.split 1 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269833933693295353124245735938398287775129787379604669397659959097465114191355878593908989915476239799891112604307888552779567675663022719208834152349932811088735451450593196215973287004117697746318829093124575302133978889525699537361410408005760 (-7532174853163021/2000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269816430155408946021003284426471425139226389655335053590552475680013089411242559611878359533277502862158899295938465582677754853385970555679814013352018723831159086348019367094768201229461502037981325491962587489872253773103119037756629894439040 (-376606724810524877/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269815518512810550297848479202158339025839441899705664240361096919885062430919957474920616062940018052779686055318167661581493688392669726433516088697286497834016547224913466172462217732084731207362271168981749700922259897014900254099350060204160 (-29422392069651951/7812500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269505716310995534493007930106466413861210200245017717184952972911572035425120153494893040130624000433145687473917513089084929469226949548137745359186987881583350780141210801042222539179926928869194896117331450250859572490785429796103437310210179 (-1882854713085243669/500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3268775646871389459744546582633737170200351613504449472067337849276095814216518537058072806197404578657956993084220744570056699153630283763535350290191645753035070905940004743827711855666886854239708970623381189961807594189814456344005064493060227 (-117652142334711019/31250000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269813643133751695923630528341018720717840175651837826430044898021945591491484768489923027593667164047942244327507431263394158318164320619307986258115370622350982241234535934342117092674527549394928984062364596623288343952460901016071294539772034 (-470758011838105349/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269802937844954573599470297464986747910982609655472495384505248495377205461712244699562579522640856852457856293308205949425225606414813877317294323507105968711847100622510790507647615815435590690218057634047792239566148223355201810269809163718785 (-117689115856883041/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269544239722503822443608387226269585083263318525334276837689246578397555887609099192410274331689526159842796923948293555346044107917412701771654553771936217683774365101575426775791638688633036943446183914224992519449424758628780657120503921651842 (-188287685615210469/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269067112033514093249809596352553939118849429879319031103163518265114208588241611391195236469078995626813772765180703064447009048276291368049682017437400993975846295353953563817584623401019466571442843419035655252447394740933762201882624609501314 (-1882602129266192839/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269573125769403209251604415820684418413059317791000882153160114683901752638434483114133180861215650101231957170640457453262289356365503008258962539737221883082559518266678806724559688772929380140358683360130675553806705962400347683716252934688898 (-941446750593743823/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269706512104991488589014055057850870604482615812559743281470742996964081722372842673773779006654369286865194346917641109928053496434710136396706469374074016098237148177293902895562185374104334095195661005454718065250963404933166245968986054230314 (-58842823048203801/15625000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269357118567481224481925754545784094164183510675515469752976640528040443211599813814203201791888546321415845474075632819292837795725590464697615351187270164732045335542433695238235128132790551639547276228841935604335919003150705888467875587604608 (-470692274259937903/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269681949848702150346749142073570755159477549742159295352011879392750492741389765932965682455956284910437003357141309537910295213107729871445113015878929683967867530473135810028620698824042385486701964557626251205297079872985216847138975166750848 (-188295618840805107/50000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269859485732977695236556725776909370228324939992532981831795694136031716048774682876871654303775103785520648370658796626883771444163779933683750440684057701139791376664731921554086172255222462816830318576016100252438707214626065905013301507551363 (-470764607115636047/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269874202249206425499897493836915329459252401752412369153662431349193670474348795954534153114236120551696199722832648208537678467823669462102096277419563503185971261906804294854066931762270614103706531764116298667747898069994183237707130616717440 (-1883066935546394817/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269876650660755721488353825913137213530933330353107479671040189323783420811141677780834704084594913384834778250873376479107852977271170561799369919539655782616127151532861234462738413908619417355047284606031682429289838315244557464806910558912641 (-376613663167219301/100000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269599928061791600617572018511410307136224515796375434451975859893174649642686621663919160801166702035344168896117751478743110726013884062092077795684201297715353730888741742128837106370769088429524803651299273275046818331096102660464497085309057 (-941454463792747919/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269876077628265207683462579169550286177473916780213461456313928488238417525435306041094702225343705772276362293724174706656545735023659288637529323938561931897220324106972791184948062960291386228999267881672318886278109987956749806769387947786368 (-470766999084075381/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269236260805885653922407636252154755553232159590696774969862710700124784569046755132480348034654328131171349965802470746122601507488516091531297763407018936045923593187045803473519449268041934380479026826902944880437820027039909151466024371970176 (-235337436438337581/62500000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269846149704111837526797129587799417137871036095487886713637766077535094575478394767972350790813007239037755795183163657820441114840202795804082438319652095689152810957688274363102906635052320264013021025836800034521835216801033044845238045913219 (-941525370848785659/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269873811545235281301711361210295792696957870117950427306963456164879427049909821657151262811294631008717964586180785401839059201829015668368581051720113757027885902245718479552815777512044213448148082879503000279705449290278858241059030495559956 (-941533352789926197/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269856959180633351804909803331264181550294463768720892392638532272561111973525432899166580926428870608863013656585167579732373202939237542022552422286297305815646177652845247728890185739398742796429060482417857084953146629532316557317692802892055 (-235382119857869001/62500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269560128350644850193651321269918731641306947144160080464359886030144430468496377494127521043674189146884170844919459798518939392260809426653521549896605152713930482512176639906079422643679824259669584275574692456229013055390331957487643547042051 (-1882886038460610807/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269877770678804795733475240541084275851873676167464963582743687169106307896427274890663486737206915720803019463145616551711477162166935089871111267248314463484003097381921125869795299693646454786326345515163997823077240526873796252187124104847490 (-1883068929390574207/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269762565101318477091963977260031408079463098273052108010449008918188360314613630727715187737517930450047768671305061225159569984089782911385916019858521971333514344760652804463366309716000660402747415820997936729253283756892213873147946504978730 (-1883002590865458533/500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3269242251600102365549637824942934907230659564016952045540410147481174021167087710333438811898063906995178846498761905753439599461718255666590188975788352909793019260154608642758929391896073287791027715735686820538904140430342127188765951342014592 (-1882702933707302913/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269594666581652704704356120939824719917175731878589124566940150949894485185619575225539350168303602720450707433121566644862940857899801643218177660591714235715802233219734482159224401186055965513338081057739558753857668267504736565546124290146432 (-1882905910393023099/500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3267650862233674105389417934740746405566005236760597011349828706632580103753832742338122487101232857994316983327823753448704190624345106242111626761463184827129369656382833418803899291455676709165963616295732553637828164584093751071366972519465091 (-94089324981770113/25000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3265984040953973900692460327486023630746586582095149793109605473286440776596857375237350462867748156747385842999557508193217847359080541011581336480622988668064228641261879289048685460690630157458337379902152643433943599090583958607138741406302509 (-470206652409159491/125000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269508242863338875810812606537711731685460055467498029940703634535398926612745309256812554083237004049688327398958828059052701096676928736040847712791182993391986955073691590014820136546832480565517631783224274980254134386359455454367270913868077 (-29419627142849701/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263598532743680101621541406299767057618490921012706267302487515688719398517126220447518880865424489053389583402833760084188768351473544208002579100558028199795597768049143892728490724524314189287220125171015567543345749371236779919901482900111661 (-23493160597670006727/6250000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3268973707737591081135063542673978016190150389867202713243583285213135992936711220484298572013939521758370790799506126208642224327488514659502743009127853016223765860170965051253618121628560701195196633065723769406737925250196425717260189771505794 (-376509661725018681/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264255254024523972868062944813413291268617716523286135690197170603424573311194158578090332997083750417097824177543221428737295190052930129179789001473800016427364205230348280139605336105340567483770693080345204562739214005772241889859180214149250 (-469957757561903187/125000000000000000:ℚ) true))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤477) (j : Fin n) :
    Fin 477 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 192 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough320 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 256 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough384 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 320 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough448 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 384 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem supportThrough477 : ∀ j : Fin 29,((model_packet0.core.support (supportIndex_packet0 448 (by decide) j)).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP25D8N64 (25/17:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet0 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet0 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet0 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet0 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet0 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet0 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet0 offset
    rwa [atIndex] at valid
  by_cases h320 : j.val<320
  · let offset : Fin 64 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet0 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough320 offset
    rwa [atIndex] at valid
  by_cases h384 : j.val<384
  · let offset : Fin 64 := ⟨j.val-320,by omega⟩
    have atIndex : supportIndex_packet0 320 (by decide) offset=j := by
      apply Fin.ext
      change 320+(j.val-320)=j.val
      omega
    have valid := supportThrough384 offset
    rwa [atIndex] at valid
  by_cases h448 : j.val<448
  · let offset : Fin 64 := ⟨j.val-384,by omega⟩
    have atIndex : supportIndex_packet0 384 (by decide) offset=j := by
      apply Fin.ext
      change 384+(j.val-384)=j.val
      omega
    have valid := supportThrough448 offset
    rwa [atIndex] at valid
  by_cases h477 : j.val<477
  · let offset : Fin 29 := ⟨j.val-448,by omega⟩
    have atIndex : supportIndex_packet0 448 (by decide) offset=j := by
      apply Fin.ext
      change 448+(j.val-448)=j.val
      omega
    have valid := supportThrough477 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269865632808782761834382581756560954086735591391098912429871699298616622377974619943767108595413364423367938441067684518625892846645188068602385801774874290077431257398301927269458150512743985503489170029409027011316514177363191188441397416853760 (-470765494491429447291/125000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3268508665824760626965954164700573350189072352275573096071711124198812700622430991417550683755280270384471042836730143846927573215623812864319240077616519832645328440207392115340370139950652655313814320757780187258751022617659441140277064105365633 (-1882280485765489859/500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269732194379330977378682882550267928461536659694724589820664642823014535355164217868118051183656481145254428915087863290644545129977407792375496711372519174601598710244473445483314434759193417055121386861517170254504048373918272142423804595454081 (-941492555888682393/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269591306527504996105637598036012315483694901293418718485415206676487577988763062353067443897750627895453059024262110953137642803545931420488416176782624341133152876233554968640302492334426701713686464816117786371795220396904399067265674817417345 (-941451995683785861/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3268619287142324848635446811287864343461289593469379783370913291014869894301241648091917703084827773460112745304666213590283999267626772643916969406160445794342903225938286914404536096934218774015265148951855858683977560318946122239070096485191809 (-470586058085009013/125000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 3269761731599514131853409127966374076572530152108565671325381319533836906355885352771380412073348864877891545397027632091183441271649917709787490368406382152635383510511696893208868235323473399457332515867939718685056224341285561420494841497944193 (-37660042915274739/10000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269141762538844508469042488864378019004694223683370317250000448157574776329999976648622024298431988018880787438870403157559818399730566575597187181178867741863076940374603737947264701697463308107504841905304185276255080612894336114540981845115009 (-470661273396481629/125000000000000000:ℚ) true))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3267519611746458534028954750174837149905317038020756104446610927735363775115089425452881431746726342149144554886516152667584955111283013699022942102287065005428769791624412313066895913266872258958476797615006218451211475796937714918295076443340929 (-9408554712880413/2500000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3269722635155515115978214347331783440484187715497884138920546040044740846322287312594429546211095663857602922254013904055173183185757359970948917785596516682812022397528388255824000729880202197676934500362333489864350042102828227710856224517271681 (-470744899851305439/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3268648824362507996121485154187707073964291481130253303130226825405648675142613595262180900587500461962700717194545718601933479517061660751917869105992786656617017703053412568817839938306996540115934104958277728943313532923208762874047869978275969 (-1882361238535962753/500000000000000000:ℚ) true)))

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269607742141204726506089162513091798338431069992411880304785734138137739277834060023483342570703553875913336840363034608395280060823400515201157371619638435069058919971425485977875839148969530557592039045714565543084496830740985720268037051506817 (-4707283633283349/1250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269056589073237211108274230435836771097536238314539412341067493209086038350428662667333738194963213858250700740202927941974111958250811315396530043667961415705618209292727521555134999098998169649079694425600350370400252586282338335021846995198081 (-1882596055989960051/500000000000000000:ℚ) true))

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree6_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree4_packet0 packedTree5_packet0

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK_packet0,packedTree5OK_packet0⟩

private def packedTree7_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 true packedTree3_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3267912503659370500963614460104506341989215533722596274203958238972594457598993303985553836424511169261204983502941621379128638175152567487328750876881111754292148731626623703989703016308527496671663427829683345725543501939241668632819391176048771 (-470484301472492223/125000000000000000:ℚ) true)

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree9_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 true packedTree7_packet0 packedTree8_packet0

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK_packet0,packedTree8OK_packet0⟩

private def packedTree10_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3269809736094044883676959064295772062508129489818388956514574145724815030264869489749501867069361635812974498405567268130419247958905567454668877275768537150176444405891580733244800799469964325186918338630043638503792132326738895231091785194737795 (-941514879027441699/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269684632682633694741597115054385607027335590282800973795895654952202200996056349443789674115551671257470113261482234164328015119549988917486226442379749834408498140584106297034070961318982002564576144210731436728655705024968089692283091493539968 (-470739434003611501/125000000000000000:ℚ) true))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269831641563333485349671456818247230244727608478125923967739258940457012271086437674683379407461609619194242248622027110979193832721515645900556406892453155413785200122294317537821047169965345521690929238014615151527237517461226525594763967496468 (-117690150679345049273/31250000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269872326870147314341658736975929061345948868054363291456398689398419633347304843928929526804817396774363380986605481797354982254129228171706316112044737249855403985087635989119461768311661219193487794778057075733187690455468554884281638657622292 (-1883065808076015127/500000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269871363133685671218016458812000841297401014563487117118559281551148953168053473182471782436680246066202557173442472631660711885590022233268527084270397664825480904202632324751653546276610405759368664794151035133410905685987208491071520805515392 (-1883065242903554573/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269879281400825261642020202385452492412731547165403711300225712662209074773120762431783226198576788104434064877874883019458666708727907777994546825498967103359078578098247247378347642388574039332006240229158875698348572864993045658657878630629657 (-941534894903380891/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269876077628265562549872540321031257929222132059153187370089669636096785222946053538024825574063814501179548477916901580393917225595653901979297021418366908206543191270849899268015021735050000824417601888944205433387792105150327272054647773102356 (-941533983955136307/250000000000000000:ℚ) true)))

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree13_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree11_packet0 packedTree12_packet0

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet0,packedTree12OK_packet0⟩

private def packedTree14_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269481987556510058410644790902989020728804283532752898561851934236353563377867776845084215053071480640891337246351856823163564554194564261247219198135332257350016960103753052465025422985980890163998458936379700986439900795030115868582931316785280 (-1882841018954063643/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269878473945952600271993095262866676555400087010960584196829188760953572965943801324274615263549700146562284776584782425110996231471547306341056291083699830647192103194091483974519847118811947993101014097969295257693318446987260738269183942549632 (-941534677165678959/250000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree10_packet0 packedTree15_packet0

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree15OK_packet0⟩

private def packedTree17_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269615478079824547710421050251513222822756891847533136941306909819061194799353143810295752105378142420981202505294651306141715227738358062609172477193803964567159289442074790363774597242996446407062118750050171072343699043420938019891212070060317 (-1882917881515529567/500000000000000000:ℚ) true)

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 true packedTree16_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269598026635800554983568801960289577491495494059257319005894666062609965301630647813564645448436723261653791738837793759880891731944088941751101538207500146139892897107088555710520318607184352232638058082912815079184857566520595201840951563551005 (-941453916411162333/250000000000000000:ℚ) true)

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 false packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 true
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269864174180625220029178707563399358339994319182457839186431793417118480552544283579423565445688043443503965226614627257750261698370208212112729954799208452615183190056970317775812709716565725185598202265678492559373453703705529116176186976592000 (-376612224429274033/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269810986346750592208680616988770681851470257819231540261000726650305389842946029842187027051737418352552054978486810814223203070832491354465890858515863797901415623055943377435407051060452268827173075619028323421236346815030166644596282990022785 (-94151525367478041/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269100061401707595244210449739318654581417105597486767145485153963341763302375632913869435278877449393892215610620627415841959729673006372661552452353243328907687604239628364240558630777303535912004679459391281021102379423026307199465074490523776 (-1882621097178186707/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269090293802440837365614931079042018185292944997888468381969226660328620270528733479106490236068059824834998401177194466955569744237088983391350466891883695956985948161663242014132711212219583077385496226160024710073051948301917501651837910880385 (-376523090116080579/100000000000000000:ℚ) true))

private theorem packedTree21OK_packet0 : packedTree21_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree22_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3268717093369650439905609577857486039727489855673120524444309918184785953952149547437699804098857192178619009713845595083148713529590129948702715006218793726887832128790823473385947632272706330934880569843677570754540721859691791905026950805057666 (-1882400542307710803/500000000000000000:ℚ) true)

private theorem packedTree22OK_packet0 : packedTree22_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree23_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 false packedTree21_packet0 packedTree22_packet0

private theorem packedTree23OK_packet0 : packedTree23_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet0,packedTree22OK_packet0⟩

private def packedTree24_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree20_packet0 packedTree23_packet0

private theorem packedTree24OK_packet0 : packedTree24_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet0,packedTree23OK_packet0⟩

private def packedTree25_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 3269773114108526271251756939471866790563172646829148756573239279695563730969321315455715327698907338997664329149870412733846055705343422205583503511992482562788969770674992727649607727353696580097961430151800789832779577516408757779706064551223427 (-1883008692784505763/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269713596870326550637441835622204001170477275250983073114105272631558078687670873008987995346470843814877871382295008251604051949016882722139871428826248269876440865340830351124844808822081806079376800289912594196847602518425065895488478572503171 (-376594884443953589/100000000000000000:ℚ) true))

private theorem packedTree25OK_packet0 : packedTree25_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree26_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269850213025406981069006073814097285177449373412692842914171499436869098867908353764772266605041499304116789064450835386319683941739462230652330766941874018282331115660349890880903401247295489426810398628044865185115153853376406825987409612538132 (-188305309289831047/50000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269864017899037204314935293665978878894753002253343730146848843189297298647982927658985068232995850077729728730302599558732925128301699206834800458952619228540437078296342348070012812816776964773424463721764836143437688876516521221788005163454592 (-7355707113455147/1953125000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269873577122852785165447844900635641376098085798599674207709005734236715705266730663868162185421558864113381228612118151598532902485350995337768598727578983979541728344858293189329460919128620944402079219126986559210659986000064016698765720166529 (-29422915173588657/7812500000000000:ℚ) true)))

private theorem packedTree26OK_packet0 : packedTree26_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree27_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 3269770379180731655899075375388872803843184045287190203557759497366354889312806197919327680458373580798771782393249676520281961992515421662914593059985931382184332564003733982982347696368326548955225607117811735779726106525332634960891968623640852 (-470751776054321787/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269806063476720204111917197360022415123606966127519958156851349487105417673800927622761012768149084468111984971585853726348818184600748465252960351607859701363825421107867098617578541558023109236241321104925254355551281203727850318821934846627969 (-235378456794168729/62500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269859850390016464492764444696302928136443467331893678959073005447236001847532324834454959526619713548444611818498065957144849464626034740153889619539223354296825260184332867756160576685536996141794593981080471771199605106385801923788496726556953 (-235382333061982573/62500000000000000:ℚ) true)))

private theorem packedTree27OK_packet0 : packedTree27_packet0.check model_packet0 (((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree28_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 false packedTree26_packet0 packedTree27_packet0

private theorem packedTree28OK_packet0 : packedTree28_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet0,packedTree27OK_packet0⟩

private def packedTree29_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269238422701190145086020149590608469397401498084922970266563732762277670619412445767129566751074417383334406557090310311712012767170396611476136784837600758030609438734906138302413810385343455741939600506034185651535081447549415194768260916453505 (-1882700764918855663/500000000000000000:ℚ) true)

private theorem packedTree29OK_packet0 : packedTree29_packet0.check model_packet0 ((((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree30_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree28_packet0 packedTree29_packet0

private theorem packedTree30OK_packet0 : packedTree30_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet0,packedTree29OK_packet0⟩

private def packedTree31_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3269833933693295353124245735938398287775129787379604669397659959097465114191355878593908989915476239799891112604307888552779567675663022719208834152349932811088735451450593196215973287004117697746318829093124575302133978889525699537361410408005760 (-7532174853163021/2000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3269816430155408946021003284426471425139226389655335053590552475680013089411242559611878359533277502862158899295938465582677754853385970555679814013352018723831159086348019367094768201229461502037981325491962587489872253773103119037756629894439040 (-376606724810524877/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269815518512810550297848479202158339025839441899705664240361096919885062430919957474920616062940018052779686055318167661581493688392669726433516088697286497834016547224913466172462217732084731207362271168981749700922259897014900254099350060204160 (-29422392069651951/7812500000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269505716310995534493007930106466413861210200245017717184952972911572035425120153494893040130624000433145687473917513089084929469226949548137745359186987881583350780141210801042222539179926928869194896117331450250859572490785429796103437310210179 (-1882854713085243669/500000000000000000:ℚ) true))

private theorem packedTree31OK_packet0 : packedTree31_packet0.check model_packet0 (((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree32_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false packedTree30_packet0 packedTree31_packet0

private theorem packedTree32OK_packet0 : packedTree32_packet0.check model_packet0 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK_packet0,packedTree31OK_packet0⟩

private def packedTree33_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree25_packet0 packedTree32_packet0

private theorem packedTree33OK_packet0 : packedTree33_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK_packet0,packedTree32OK_packet0⟩

private def packedTree34_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3268775646871389459744546582633737170200351613504449472067337849276095814216518537058072806197404578657956993084220744570056699153630283763535350290191645753035070905940004743827711855666886854239708970623381189961807594189814456344005064493060227 (-117652142334711019/31250000000000000:ℚ) true)

private theorem packedTree34OK_packet0 : packedTree34_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree35_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 true packedTree33_packet0 packedTree34_packet0

private theorem packedTree35OK_packet0 : packedTree35_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK_packet0,packedTree34OK_packet0⟩

private def packedTree36_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269813643133751695923630528341018720717840175651837826430044898021945591491484768489923027593667164047942244327507431263394158318164320619307986258115370622350982241234535934342117092674527549394928984062364596623288343952460901016071294539772034 (-470758011838105349/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269802937844954573599470297464986747910982609655472495384505248495377205461712244699562579522640856852457856293308205949425225606414813877317294323507105968711847100622510790507647615815435590690218057634047792239566148223355201810269809163718785 (-117689115856883041/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269544239722503822443608387226269585083263318525334276837689246578397555887609099192410274331689526159842796923948293555346044107917412701771654553771936217683774365101575426775791638688633036943446183914224992519449424758628780657120503921651842 (-188287685615210469/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3269067112033514093249809596352553939118849429879319031103163518265114208588241611391195236469078995626813772765180703064447009048276291368049682017437400993975846295353953563817584623401019466571442843419035655252447394740933762201882624609501314 (-1882602129266192839/500000000000000000:ℚ) true))

private theorem packedTree36OK_packet0 : packedTree36_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree37_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269573125769403209251604415820684418413059317791000882153160114683901752638434483114133180861215650101231957170640457453262289356365503008258962539737221883082559518266678806724559688772929380140358683360130675553806705962400347683716252934688898 (-941446750593743823/250000000000000000:ℚ) true)

private theorem packedTree37OK_packet0 : packedTree37_packet0.check model_packet0 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree38_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 true packedTree36_packet0 packedTree37_packet0

private theorem packedTree38OK_packet0 : packedTree38_packet0.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK_packet0,packedTree37OK_packet0⟩

private def packedTree39_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree35_packet0 packedTree38_packet0

private theorem packedTree39OK_packet0 : packedTree39_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK_packet0,packedTree38OK_packet0⟩

private def packedTree40_packet0 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269706512104991488589014055057850870604482615812559743281470742996964081722372842673773779006654369286865194346917641109928053496434710136396706469374074016098237148177293902895562185374104334095195661005454718065250963404933166245968986054230314 (-58842823048203801/15625000000000000:ℚ) true)

private theorem packedTree40OK_packet0 : packedTree40_packet0.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree41_packet0 : ClippedChartTree 477 51 4 :=
  .split 2 false packedTree39_packet0 packedTree40_packet0

private theorem packedTree41OK_packet0 : packedTree41_packet0.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet0,packedTree40OK_packet0⟩

private def packedTree42_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree24_packet0 packedTree41_packet0

private theorem packedTree42OK_packet0 : packedTree42_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet0,packedTree41OK_packet0⟩

private def packedTree43_packet0 : ClippedChartTree 477 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269357118567481224481925754545784094164183510675515469752976640528040443211599813814203201791888546321415845474075632819292837795725590464697615351187270164732045335542433695238235128132790551639547276228841935604335919003150705888467875587604608 (-470692274259937903/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269681949848702150346749142073570755159477549742159295352011879392750492741389765932965682455956284910437003357141309537910295213107729871445113015878929683967867530473135810028620698824042385486701964557626251205297079872985216847138975166750848 (-188295618840805107/50000000000000000:ℚ) true))

private theorem packedTree43OK_packet0 : packedTree43_packet0.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree44_packet0 : ClippedChartTree 477 51 4 :=
  .split 0 false packedTree42_packet0 packedTree43_packet0

private theorem packedTree44OK_packet0 : packedTree44_packet0.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree42OK_packet0,packedTree43OK_packet0⟩

private def packedTree45 : ClippedChartTree 477 51 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269859485732977695236556725776909370228324939992532981831795694136031716048774682876871654303775103785520648370658796626883771444163779933683750440684057701139791376664731921554086172255222462816830318576016100252438707214626065905013301507551363 (-470764607115636047/125000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269874202249206425499897493836915329459252401752412369153662431349193670474348795954534153114236120551696199722832648208537678467823669462102096277419563503185971261906804294854066931762270614103706531764116298667747898069994183237707130616717440 (-1883066935546394817/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269876650660755721488353825913137213530933330353107479671040189323783420811141677780834704084594913384834778250873376479107852977271170561799369919539655782616127151532861234462738413908619417355047284606031682429289838315244557464806910558912641 (-376613663167219301/100000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269599928061791600617572018511410307136224515796375434451975859893174649642686621663919160801166702035344168896117751478743110726013884062092077795684201297715353730888741742128837106370769088429524803651299273275046818331096102660464497085309057 (-941454463792747919/250000000000000000:ℚ) true))

private theorem packedTree45OK : packedTree45.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree46 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269876077628265207683462579169550286177473916780213461456313928488238417525435306041094702225343705772276362293724174706656545735023659288637529323938561931897220324106972791184948062960291386228999267881672318886278109987956749806769387947786368 (-470766999084075381/125000000000000000:ℚ) true)

private theorem packedTree46OK : packedTree46.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree47 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree45 packedTree46

private theorem packedTree47OK : packedTree47.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree45OK,packedTree46OK⟩

private def packedTree48 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269236260805885653922407636252154755553232159590696774969862710700124784569046755132480348034654328131171349965802470746122601507488516091531297763407018936045923593187045803473519449268041934380479026826902944880437820027039909151466024371970176 (-235337436438337581/62500000000000000:ℚ) true)

private theorem packedTree48OK : packedTree48.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree49 : ClippedChartTree 477 51 4 :=
  .split 2 true packedTree47 packedTree48

private theorem packedTree49OK : packedTree49.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree47OK,packedTree48OK⟩

private def packedTree50 : ClippedChartTree 477 51 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3269846149704111837526797129587799417137871036095487886713637766077535094575478394767972350790813007239037755795183163657820441114840202795804082438319652095689152810957688274363102906635052320264013021025836800034521835216801033044845238045913219 (-941525370848785659/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3269873811545235281301711361210295792696957870117950427306963456164879427049909821657151262811294631008717964586180785401839059201829015668368581051720113757027885902245718479552815777512044213448148082879503000279705449290278858241059030495559956 (-941533352789926197/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269856959180633351804909803331264181550294463768720892392638532272561111973525432899166580926428870608863013656585167579732373202939237542022552422286297305815646177652845247728890185739398742796429060482417857084953146629532316557317692802892055 (-235382119857869001/62500000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3269560128350644850193651321269918731641306947144160080464359886030144430468496377494127521043674189146884170844919459798518939392260809426653521549896605152713930482512176639906079422643679824259669584275574692456229013055390331957487643547042051 (-1882886038460610807/500000000000000000:ℚ) true))

private theorem packedTree50OK : packedTree50.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree51 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269877770678804795733475240541084275851873676167464963582743687169106307896427274890663486737206915720803019463145616551711477162166935089871111267248314463484003097381921125869795299693646454786326345515163997823077240526873796252187124104847490 (-1883068929390574207/500000000000000000:ℚ) true)

private theorem packedTree51OK : packedTree51.check model_packet0 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree52 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree50 packedTree51

private theorem packedTree52OK : packedTree52.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree50OK,packedTree51OK⟩

private def packedTree53 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3269762565101318477091963977260031408079463098273052108010449008918188360314613630727715187737517930450047768671305061225159569984089782911385916019858521971333514344760652804463366309716000660402747415820997936729253283756892213873147946504978730 (-1883002590865458533/500000000000000000:ℚ) true)

private theorem packedTree53OK : packedTree53.check model_packet0 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree54 : ClippedChartTree 477 51 4 :=
  .split 2 false packedTree52 packedTree53

private theorem packedTree54OK : packedTree54.check model_packet0 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree52OK,packedTree53OK⟩

private def packedTree55 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree49 packedTree54

private theorem packedTree55OK : packedTree55.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree49OK,packedTree54OK⟩

private def packedTree56 : ClippedChartTree 477 51 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3269242251600102365549637824942934907230659564016952045540410147481174021167087710333438811898063906995178846498761905753439599461718255666590188975788352909793019260154608642758929391896073287791027715735686820538904140430342127188765951342014592 (-1882702933707302913/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3269594666581652704704356120939824719917175731878589124566940150949894485185619575225539350168303602720450707433121566644862940857899801643218177660591714235715802233219734482159224401186055965513338081057739558753857668267504736565546124290146432 (-1882905910393023099/500000000000000000:ℚ) true))

private theorem packedTree56OK : packedTree56.check model_packet0 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree57 : ClippedChartTree 477 51 4 :=
  .split 0 false packedTree55 packedTree56

private theorem packedTree57OK : packedTree57.check model_packet0 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree55OK,packedTree56OK⟩

private def packedTree58 : ClippedChartTree 477 51 4 :=
  .split 1 true packedTree44_packet0 packedTree57

private theorem packedTree58OK : packedTree58.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree44OK_packet0,packedTree57OK⟩

private def packedTree59 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3267650862233674105389417934740746405566005236760597011349828706632580103753832742338122487101232857994316983327823753448704190624345106242111626761463184827129369656382833418803899291455676709165963616295732553637828164584093751071366972519465091 (-94089324981770113/25000000000000000:ℚ) true)

private theorem packedTree59OK : packedTree59.check model_packet0 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree60 : ClippedChartTree 477 51 4 :=
  .split 2 true packedTree58 packedTree59

private theorem packedTree60OK : packedTree60.check model_packet0 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree58OK,packedTree59OK⟩

private def packedTree61 : ClippedChartTree 477 51 4 :=
  .split 0 false packedTree9_packet0 packedTree60

private theorem packedTree61OK : packedTree61.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree60OK⟩

private def packedTree62 : ClippedChartTree 477 51 4 :=
  .leaf (decodeClippedLeaf 16 3265984040953973900692460327486023630746586582095149793109605473286440776596857375237350462867748156747385842999557508193217847359080541011581336480622988668064228641261879289048685460690630157458337379902152643433943599090583958607138741406302509 (-470206652409159491/125000000000000000:ℚ) true)

private theorem packedTree62OK : packedTree62.check model_packet0 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree63 : ClippedChartTree 477 51 4 :=
  .split 2 false packedTree61 packedTree62

private theorem packedTree63OK : packedTree63.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree61OK,packedTree62OK⟩

private def packedTree64 : ClippedChartTree 477 51 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3269508242863338875810812606537711731685460055467498029940703634535398926612745309256812554083237004049688327398958828059052701096676928736040847712791182993391986955073691590014820136546832480565517631783224274980254134386359455454367270913868077 (-29419627142849701/7812500000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3263598532743680101621541406299767057618490921012706267302487515688719398517126220447518880865424489053389583402833760084188768351473544208002579100558028199795597768049143892728490724524314189287220125171015567543345749371236779919901482900111661 (-23493160597670006727/6250000000000000000:ℚ) true))

private theorem packedTree64OK : packedTree64.check model_packet0 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree65 : ClippedChartTree 477 51 4 :=
  .split 1 true packedTree63 packedTree64

private theorem packedTree65OK : packedTree65.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree63OK,packedTree64OK⟩

private def packedTree66 : ClippedChartTree 477 51 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3268973707737591081135063542673978016190150389867202713243583285213135992936711220484298572013939521758370790799506126208642224327488514659502743009127853016223765860170965051253618121628560701195196633065723769406737925250196425717260189771505794 (-376509661725018681/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3264255254024523972868062944813413291268617716523286135690197170603424573311194158578090332997083750417097824177543221428737295190052930129179789001473800016427364205230348280139605336105340567483770693080345204562739214005772241889859180214149250 (-469957757561903187/125000000000000000:ℚ) true))

private theorem packedTree66OK : packedTree66.check model_packet0 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree67 : ClippedChartTree 477 51 4 :=
  .split 0 true packedTree65 packedTree66

private theorem packedTree67OK : packedTree67.check model_packet0 ((tailRatioRanges (1/4:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree65OK,packedTree66OK⟩

private def packedTree68 : ClippedChartTree 477 51 4 :=
  .split 1 false packedTree0_packet0 packedTree67

private theorem packedTree68OK : packedTree68.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree67OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet0=packedTree68 from rfl]
  exact packedTree68OK

private theorem numeric310Positive0BoxG6S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (25/8:ℚ) (25/17:ℚ) supportGrid310SharedP25D8N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP25D8N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet0,asRow,Row.eval]
    simp
  exact tree_packet0.sound ⟨hCore,cap_checked_packet0,bank⟩ ranges tree_checked_packet0




private theorem physical310Positive0BoxG6S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(25/8 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet0.core.parameters.k:ℝ) (model_packet0.core.parameters.A:ℝ)
      (model_packet0.core.parameters.d:ℝ) X model_packet0.core.orders model_packet0.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet0.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet0.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet0.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet0.core.parameters.firstTail:ℝ)+(model_packet0.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG6S0Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet1 : Array ℕ := #[973881528938884118187546756949209549660024848394988373832559112450061454051827839544789627456133544301150339281256530388182150995474013969814003341265121323187657448485720089994498846695814845094661539538637867139338623718349300364589799120604788688405426860913507682387405653841872365818090604678970678563273606808315487649656111176840778031758473246890949253369737443151174888762757481741845902409723805087976088,
  974431710814168215859106945918092758776577283466671932864504687110385610974387547723857461652702535725564554180002624478529414283237260882179820941982292860038456383359432718304981695791957174112520345914352352157926209481879162052465165677563225390817149542569004973404537216929043229419233915441283290798094686613802033029149200043658052869606762113702377690295724607951936017086124692595626210270085515237365785,
  878516079989924897392581903893986480862401769846448834249091133427300995827450314341946755991952172605460552686189485559556729191888402697751949182713729913217648616767399355743220569755818919481677412211623185175281643976506596011724518995113646858220507411172533762698592449176873938686407102310979497598048161168448978527389782189289636527829522856248715162751700481403087729334086362137914418254087185449449732,
  978497539750132094933076845005083334400824886155659201238513299687023920502346809872862152770076463560281804520070615375248779158631488044116359041211816512234665401033587683349956093205074329592087962689558925704505731661649476739818795643208176628187342655829006615185093963862643520052672221112273894621758316995585622861392598399162510726029349620557511297303945388805125574008544960682018735945703873114155734,
  979123902091548829509515558517767984660109519773888107662326596456250553745245686404136145112017784279093626284274353184144790540805931200206683388163528710182352762478094895334812608875495965191788466536384203356169896208667438437670817186467158134032742010819840028232649917114478458052277761773510657522063721724752748499817856790638939126941795805775827894630049026180921484342463408916162878051589060167184859,
  982611535765169541645162308876078296084806807716858334348954750347737603737264815817361458613795212589396861202459136589376325309170100063881115095487755518299996722417497411312160640834593166069259454235834511742805858640448472226822924463078338934977309637822224854138839980720037853353096358447997483100687030409651521316379699138536864186554384757281590572610397368195765603027345367507738812609000516371457806,
  865860367033209803779252681643310353189068850021730966726347573951911004761272320386245514030618958308722848080494714202902761902590709420159680669851536584540640985846980566165741963143861647223787185830234002160608887382695582375907586490105384206578667936758481935658742421715125686726000081521692245730758189868918701661257608774861514272340960032224515505047331309322688935703530792267907812900162940228929357,
  975904277616341623444773497559853554731118318349149273131996821743461529411643019937982826011995644981323635081842906784221194886965752068020911683040737663303172447478729728580156826851839886372227613399684619681935048816861539195164416778491035465601169339518244062201712201213148756186099782870497697977889715841885319405379773400647831190667003914734462212454464978875417116949640758179756074798983828490018098,
  973952104422607303070559306129991083442906552286248400890147061669222179713882245080495003269391355956980697849079733044874534322188241210086730173310993640299356500347541063857518295319077507070375133876595955620882442671045257852177856485173358327834785954447569152055974054625206935215471367791192556737852974164809846949538956079753431376876415530251083175173159640124402121688249952622877702721991107201651372,
  415360512815603619415133038898561702513106132535513184598226733696347650715676641559927940532526583912046544754153868277462369466731006662225936433621217343403974966731250847961427399762358574486819621651067570762920838774177135009702508006825529393753587004914827553223035177571365600488508013149165291609292005751659468418971924398138544621829836018976756083322490936722040258911723124091639742663230018766828621,
  984307932014171380333513138956355299726298485113673103054463770757363730327834992277696841300524874175608792901770767450846512836950795217042243685624392544838561955367099159782187486039539962116718446365786958567249319862105324258312981052807589279507045309805491319163534165890478415540074538735907734677791940750782750536509893380444766853193424112922364156916297011439835406963022413293647631438256425335935323,
  977799846313972082322483280947780702221388839082901969872220296056916892716717356986028009566655362976244698296171867588973224220301069580927646666218022341280721228381071453143014248981147217594370155704874466648015513756376432041490687888762746379744907423143166518605678811927625405031607373208919417993422067818315298336436865315643332586550101769583631635635506588879454419973838814428898605584721218893649217,
  868098544487164477498325572058112715775980465576370412834675023144226048193047930134171427286951153628760012458070487593400632615124932521840964323825020361968689079638047580555233745678790256788959394615649933704498450677251242500539131862346395430894969707120510794855176422281799844429915687775480403081973258977074943522280210296364190897855744870545004788215160952649134543652583321135197600293730318821376251,
  979212542209408651182647517285462679202485739137216170647685710422799440157830853067097020797963386882588876556731145453129468462617362605296136219563832282295617936979374121447090339067763803136620690506740114578844279512335286429722387667590771849820856596999545863643120963166237542275485708825669381045511523593293473588995548443245969749699364683994179822094878529521665936416331149321522034172980025998360009,
  427858577012051706843711086168587148868036723617328697552878660604737265101854618786439464480343594439863072714024464895413482970526164952967246418761301437596069268796867304845016937343754637310462986254095388673231003088010270663359953250950971947154547682934633866509742474686352902874998196436211519815659942390072172683430839343183605577012581811203541384984858259013107832127182764565548297426352132432079849,
  438587472071430028229633965811362025766340376296985007703249490655177886557324501364012256720071733293579792891589957320354813091433106083917613322407935199369565191003778915284132601950057890517264643639799607323883777699804436001899070898409440103538018060599770210504056711714246672466311325894168997285478347862755763512175929355966379626112823065526123997162427350695916233734290141033307010612267709276694091,
  443750693090285833179497398432160942314177216108269968041864834420121158505684890985191254734592986307178277231998229022715216293963648576613667844644315666654067417248573577942950870608733687002447739569463701394529588800027990652820053942871129061832555743882612247287459720533408055407289700650386487312465117842373246693034197778753570273034363672002393774764315411630733039138252285734488142892403170955755168,
  889397616805103865301633791677433786453121557843106731069988025568620461626305749993742183778638009036535216842438058680431456843416431851897060541316901968363985934629604569425168791865979347332540093485481224541297111032123017919069982157127341387186013392324226579062470547915439519438895659859498699631547096350200364658483049143525942786313176305545897238569491888851854995570699998497991441228052384548664250,
  251407547831774724568316803006830606770671661493450675349579191156128679654586]

private def model_packet1 : ClippedChartReplay 128 291 40 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(552394751/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(551829793/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(150529471/39062500000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9996287846431/10000000000000:ℚ),(4264548321/625000000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990147442187/5000000000000:ℚ),(12261746581/625000000000:ℚ),(55039533/62500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(7971908337/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9942745400073/10000000000000:ℚ),(6194560337/156250000000:ℚ),(55039533/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9976585089641/10000000000000:ℚ),(12261746581/625000000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4969527658201/5000000000000:ℚ),(619383991/15625000000:ℚ),(33992993/5000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9967850746141/10000000000000:ℚ),(18501904831/625000000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(10009628962929/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(63257051/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(552394751/625000000000:ℚ),(1726031/1953125000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4992491389637/5000000000000:ℚ),(4852212027/312500000000:ℚ),(244286371/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4986095159829/5000000000000:ℚ),(741080457/31250000000:ℚ),(488069643/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1999257769337/2000000000000:ℚ),(2132024097/312500000000:ℚ),(551829793/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2132024097/312500000000:ℚ),(-3159323523/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996058116197/2000000000000:ℚ),(3065795261/156250000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1998516097283/2000000000000:ℚ),(2132024097/312500000000:ℚ),(4260190063/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9953844652323/10000000000000:ℚ),(10539245299/312500000000:ℚ),(55039533/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2494966398547/2500000000000:ℚ),(12263016597/625000000000:ℚ),(244286371/156250000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9927946397073/10000000000000:ℚ),(14238996049/312500000000:ℚ),(549166897/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(156267261323/156250000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4989015510257/5000000000000:ℚ),(12261746581/625000000000:ℚ),(281425919/62500000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9927959623273/10000000000000:ℚ),(7118671387/156250000000:ℚ),(273756811/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9973700541243/10000000000000:ℚ),(12258089907/625000000000:ℚ),(713265117/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1988551385381/2000000000000:ℚ),(619383991/15625000000:ℚ),(273756811/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9942745400073/10000000000000:ℚ),(6194560337/156250000000:ℚ),(959903891/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9976629353393/10000000000000:ℚ),(12250680643/625000000000:ℚ),(33992993/5000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9951595472409/10000000000000:ℚ),(5269008433/156250000000:ℚ),(1403472921/312500000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9925706453997/10000000000000:ℚ),(7118671387/156250000000:ℚ),(1400341449/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(9936192997671/10000000000000:ℚ),(4953602739/125000000000:ℚ),(711412801/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(2387203563/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18501904831/625000000000:ℚ),(-13687423367/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(17227055683/312500000000:ℚ),(300751241/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9935908720341/10000000000000:ℚ),(18501904831/625000000000:ℚ),(18358216463/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9967775520681/10000000000000:ℚ),(4630177799/156250000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(197882013/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(6049473477/2000000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(6049473477/2000000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(6049473477/2000000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(6049473477/2000000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(197882013/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(10820509379/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(431583729/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(941290787/625000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(6129290971/10000000000000:ℚ)⟩],![⟨(10820509379/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(6129290971/10000000000000:ℚ)⟩],![⟨(10820509379/1250000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(431583729/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(10820509379/1250000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(6129290971/10000000000000:ℚ)⟩],![⟨(13368078399/2500000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(6129290971/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(13368078399/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(941290787/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(941290787/625000000000:ℚ),(941290787/625000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313354396893093939489621705346760944725671566485280281360174523987761091080641830004010604569415457219251863029124329404177746832218821120587359818246277433218892586196322296109664131441025199204467563882771487806465002975365692707512922841567488 (-29575649577257111239607/7750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3311807782201704874066958790948155903544315716333626031952997780578619467496241504370577909224551022217609502589586711337424627566751116650366666549763739972160097136500620664352673352318233189803357901451938143234182419075925869072352583631827073 (-7390461162999134828337/1937500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314065868823695376406630176753983327886387689543141329876685477887604840135906011494006679122137357926384784554756335702312851897807005887658079384157296444843517120774636105651790307440781951451298908757408489376104540543159263363225451572809857 (-462218751600835942513/121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313102366785076079074218943314585508281636325113776710188218635298481507255322744529489179680101090734430317003354455078326478953997287048317321124571781413885780173066345406699153988164569898602244503628979424999053907765939262777840651436433537 (-739335004152201954537/193750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314226265827124288034529229904133060009229350441521425065622520956329935184476373855322338888251351103837538917315055787178824686735483110616259873356956346229070118541499363752907938764152029399833636513264342580406532592262901821081834838630529 (-59166865137731308058343/15500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314227021188134333543880439121281163534022990358072225478048395170754208962207115278622187429005274172417955936732059842801675826768619373373911799404901452582122133219561048051481171298110431036755986502414843808233536922604695986439625526141057 (-295834385793109209261/77500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314154636765833639145393975568741318877379957245592446044122265206290995555502590667864396208576674205762898927437789186598861127020458781755369669682880006223728099479186543890324323743919981031385905307438857014839240115339630120964085084106881 (-59165584890209377068081/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3305812794428712220757745530176200428118641440607563890587647131463226283176492483439781407186614988283108768272027075471981692469101989607645087428001773025536766644760797249302797838260298007105848855526857814390642101279600355522672705250099329 (-3688541499301267586913/968750000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314229130989575826967199056849003432980591054161834926303775212472503439913728173522804070347123327609414581951570637964183527882155288254381103196766057875864115834744907549092437371381925258902004379436939207705010252043989637095787863891579011 (-7395864546101637181497/1937500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314240226982342787588852760732124623670861829053713483171489879674486093067428506827823387291733456440661332993437316549174060552100642355885714802189359622578822021472228883790888396224399393461709213390355845552098918594341420643059031366717711 (-59167112669695572253703/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314215768913778275325713378962916194472755631586226681310711818677146754116121611878739652775896587612622272736840367637857027155192523420485903546466629472111971669536654113010322004922879318739315124963348408469515523691022569004836974475366672 (-59166675814449459178641/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313326109925616382710720604003407045354272925144484392509195342050140031349696319502156094892114995875893485546138270847693989876531542431594774195587610939802030454161763507622866295404460906104626334381761131197768157259783410710584870383931523 (-3696924643553991632397/968750000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314213112126777936912897345935711407958114075022929799303872959658075330339313171961046147604192415771709901103764310643184684585596376775166309851824735745779635737453571319881153575993142142868839620341515177128941391967193421682956301776257154 (-29583314775253927877141/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313805165087528894560410739470769080816779267781621482724883899291676801013549349301558396619926209450029157184680503290309141146062953791894641562587532953035899448520480243588403508754512327871745025242742162066322143921491656718433932551946368 (-59159346528325137220649/15500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314230381242281768243204869287567989529208247089220612872740276899383466656713112961145271721578178689642699092033219012105953071657407876811925739108228387828026261663140361371937158423879617066536207959210368115091798804445417441753529025208451 (-59166937911562094737641/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314242935863206469119495468613862812949168673256562340297269057154481189678194889810032316920755797988250420281986317086593124305039538927278682464925083873292454858851131364114286746000884559202096233022039730409128760045916967041372416805196047 (-59167162041076059351663/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314224364401133611058665359092579032442923250279869913367891610628805990752150631212720506605245639793460784790442158042202044182736364218113386165928229083490802907472733995749488552320079356883174500995647973224095811717832809048093411375939715 (-59166829746409222013589/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313980617217294357897790312344405640241510655411856065715531890742039264797555331084639838908810466372797924015881475797387461517836674884946554519686438986259476422081545442140727978662562947002592084632987739119835492079928743721347742599500054 (-59162479386738283811871/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313810348426873635418193548467900388526381617738384940903640453549605935661018333355630897584798185416803915840558052325519341505989423822606262851467450137315116251433756247475016067398177275669093934319041557403317090861759866707828060487245955 (-11831887832202690789557/3100000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314239471621332855183932347965177099807082145318557014093858398789471309583325934139954083657509858469011032889954646094085532237818208895439415594803305127945145942092358457868719208039691403814179174550045996305134291705553667054838773219831938 (-11833419984910532857687/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314116582199089843031454327121142831098595851623011525197870304049447120288334922629706841748922249246069341342286725363965483571124954607450268033608202206136522454452794989895655953254036329061936480164588996677367594014156702092864695181803648 (-11832981103201596911491/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313434934004915745384431804138742295575139951740850353242088811614372783910268115721592906456064732779617370362832297899721420468929814174306630018248577286849723689870767501244511455177655061203192787140389518518478529834681619946054702936133762 (-59152738296385154499681/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313873876892505302396710057809360710802480624706073054748788016027491819258417574551293394026332380035132948750554058382437899111218072367192405442253462181812516700610867856630334958113032228397031982810703026690119813444752929120200484551414025 (-3697535773874870668997/968750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313981737235343750460638001311882788223891967065716353225795773095412679700122803113620870455306060520421228627838450520146143725211047743320658191693161338303449772895118108934650570828935601228106905780355159169242144751721685968371317482213651 (-7395312416804671227921/1937500000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313681884961314874957281267044256473498012846307682231755992640896773471899583404809134671371890201882418274300520704578463465130840145162156325938337156856853673476514089722912538774276581082357164668895286476828337734992068470979809684800663680 (-59157145728661864629783/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314026251441068937330929071688663110198235528726936554288800986345283469359124299181760730216570886568688325959378248160944982397077035746577562777238922168868999049450660534467901175416716167775899326426863345196958656617959641703659746993721472 (-3697705863361402387017/968750000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314240305123136767020639035111341427770490980988270751958730124456906376307937750512222624271233249505952408595019448472914610323885280127168600779391680482017704501313139703843643554350786106269618998240850182930099448515263878882893616082604291 (-59167114578728733494643/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314135492271270332161400932754862317541541460941285017772959265790844556379477536806440651882968253522786568273988038613269945285344590389759062331151017037873176219269801720757292543390823901253543649686249327045145395881396378356811888580763778 (-59165243134154646835969/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312989166821305428092083172984585123266727002491443496256935853403726525033576255133946529893588876663113722972468099204006906709803391691195075070653396382217450135716524555090624518645235529552267587745875438114515804312478944099351895715893523 (-11828956247942644134901/3100000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314219754094279571038152621773979924972687278598770939926329848515182758164600373499220437477503824372949896840821852487410325249049999615268566912614403609402626512885840599332697051799609671136791147694960690397729915086857766972678380086833283 (-14791686864100427226999/3875000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314133773173799505862019695776532850324068530070125725382577207877171857908337974766759885164469676821590469526765208084351005102318252110923116488105720183185609337617193121520905296064788355706380979515529467036962589154617625779829145963352335 (-5916521345888701632529/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314126922830847157944921514449468811673846937773073810956851680452139918960980779437571064653904539515122181351413553979944306259313339837322081535978105434941874027305098925372594057919313432587153960341510764058885564978081657051194913193353345 (-29582545175049037795919/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314203136152060129340999358123168511509902670413158824867266406288629656117537416347927324295364952879408549824952495270980248544344781105704602014823264880663813899664521028739931871158822696802887841733747847440750386743444898021104254819250304 (-59166451341760264285353/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313711995213988657545812204496510885335983793808644215049588499841702329283716952877035078117357484769315337503252804074450283270925852256707858566926230206702792069358386177226003283369989846950036222188912153207783660509658040241512920676110466 (-473261467292592062799/124000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313718428806038676748445480327610211611930913363188766371046714168884500969795533157113558508955536367280038277542842155886984913884703350101142433048010940998678915969593696967479728060061936740318495932025387471601336884218271788489251739754627 (-29578899333906959506857/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314231344978743234048767274737203863944035230551665597644139882363202590594471379728791569217596512636111454680150590490832553035966387953784562306037203223278146926222600348375505153454483999304426594948792078867334245469729065014703686759645314 (-29583477465346330438809/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313909639329287712542438845770742393742100027644930332037799044030295950112956735059299618024441277407122076466743399439766303606437725548477843875313131160888498442455009033416741847573903135377428475702190823275870769526728791383100808577437971 (-462196967338679016609/121093750000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3313622732380154183097214969298556181837557291717157586345446269992256649382758717831386750930830763108991953218014278042936554321095042355612625249037563158409111933106495051841656705278953762501763664339326384458619595817223848968429293591830656 (-59156089999828770985569/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313959727578328906114309785622836668975271588585446478762401964673312143360902531095092445230285785972958759685446163332815568168199317058670749203523092320506965931359279109779357486609189203196643623914797371105576329241346553493953028336992384 (-236648424764899010629/62000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 3310389683069737087055608239622737152286866388160885080676431350148502934045401450939654618499675815400508540503178878343353755048763139043978192365160284875955556152132789169823792507017143847004165573634414199669722651405095465660939114809676043 (-59098371394022134033899/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3309424227511264347881390180704069363484942166079730160178439093342259514566379799270636016144541728684784758069021534166051529677877671439602298258667500591203802636437019569201984930501882041088785226968613650267119933713325617016610001550967074 (-29540568583905076400673/7750000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313861400412374682596193942494551345361405566892175741924143996503313072702825797411842375239330969188531129614894174786606509122200621442820311773100080494505451547578726795050602976745521803578126605884958091247930402608355533566254690143469858 (-147900876757021932267/38750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307559683975470041619994963785444652677066699280483510950634106668666976399838575446357286482615343591569392379320467301606742466789365462918722245487169218280860449894627650499668231461552379069803551124788894456432057966691900507952558235132194 (-11809569975647629328703/3100000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3313255887398620712151455986866643107912546939401249562702950334139160404310237120048527445238157024211443769792665478456099167942109432785501530999464163767682010828840257988925618080933199538151768358174505170281476616435324624046347373416562818 (-1848423144248801616981/484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304116982914387716848343751934858938461085302891682524329267672518763525130635800439111446502213190582580388109454608529152364453795243594375263642194677275156573065799697745071196289904705813555265606428966446442983243979799101776291928818671746 (-14746597188974437734189/3875000000000000000000:ℚ) true))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤291) (j : Fin n) :
    Fin 291 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough192_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough256_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 192 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough291 : ∀ j : Fin 35,((model_packet1.core.support (supportIndex_packet1 256 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex_packet1 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64_packet1 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128_packet1 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet1 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192_packet1 offset
    rwa [atIndex] at valid
  by_cases h256 : j.val<256
  · let offset : Fin 64 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex_packet1 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough256_packet1 offset
    rwa [atIndex] at valid
  by_cases h291 : j.val<291
  · let offset : Fin 35 := ⟨j.val-256,by omega⟩
    have atIndex : supportIndex_packet1 256 (by decide) offset=j := by
      apply Fin.ext
      change 256+(j.val-256)=j.val
      omega
    have valid := supportThrough291 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3313354396893093939489621705346760944725671566485280281360174523987761091080641830004010604569415457219251863029124329404177746832218821120587359818246277433218892586196322296109664131441025199204467563882771487806465002975365692707512922841567488 (-29575649577257111239607/7750000000000000000000:ℚ) true)

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3311807782201704874066958790948155903544315716333626031952997780578619467496241504370577909224551022217609502589586711337424627566751116650366666549763739972160097136500620664352673352318233189803357901451938143234182419075925869072352583631827073 (-7390461162999134828337/1937500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3314065868823695376406630176753983327886387689543141329876685477887604840135906011494006679122137357926384784554756335702312851897807005887658079384157296444843517120774636105651790307440781951451298908757408489376104540543159263363225451572809857 (-462218751600835942513/121093750000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313102366785076079074218943314585508281636325113776710188218635298481507255322744529489179680101090734430317003354455078326478953997287048317321124571781413885780173066345406699153988164569898602244503628979424999053907765939262777840651436433537 (-739335004152201954537/193750000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3314226265827124288034529229904133060009229350441521425065622520956329935184476373855322338888251351103837538917315055787178824686735483110616259873356956346229070118541499363752907938764152029399833636513264342580406532592262901821081834838630529 (-59166865137731308058343/15500000000000000000000:ℚ) true))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3314227021188134333543880439121281163534022990358072225478048395170754208962207115278622187429005274172417955936732059842801675826768619373373911799404901452582122133219561048051481171298110431036755986502414843808233536922604695986439625526141057 (-295834385793109209261/77500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314154636765833639145393975568741318877379957245592446044122265206290995555502590667864396208576674205762898927437789186598861127020458781755369669682880006223728099479186543890324323743919981031385905307438857014839240115339630120964085084106881 (-59165584890209377068081/15500000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 true packedTree1_packet1 packedTree2_packet1

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree2OK_packet1⟩

private def packedTree4_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3305812794428712220757745530176200428118641440607563890587647131463226283176492483439781407186614988283108768272027075471981692469101989607645087428001773025536766644760797249302797838260298007105848855526857814390642101279600355522672705250099329 (-3688541499301267586913/968750000000000000000:ℚ) true)

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314229130989575826967199056849003432980591054161834926303775212472503439913728173522804070347123327609414581951570637964183527882155288254381103196766057875864115834744907549092437371381925258902004379436939207705010252043989637095787863891579011 (-7395864546101637181497/1937500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314240226982342787588852760732124623670861829053713483171489879674486093067428506827823387291733456440661332993437316549174060552100642355885714802189359622578822021472228883790888396224399393461709213390355845552098918594341420643059031366717711 (-59167112669695572253703/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314215768913778275325713378962916194472755631586226681310711818677146754116121611878739652775896587612622272736840367637857027155192523420485903546466629472111971669536654113010322004922879318739315124963348408469515523691022569004836974475366672 (-59166675814449459178641/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3313326109925616382710720604003407045354272925144484392509195342050140031349696319502156094892114995875893485546138270847693989876531542431594774195587610939802030454161763507622866295404460906104626334381761131197768157259783410710584870383931523 (-3696924643553991632397/968750000000000000000:ℚ) true))

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree7_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3314213112126777936912897345935711407958114075022929799303872959658075330339313171961046147604192415771709901103764310643184684585596376775166309851824735745779635737453571319881153575993142142868839620341515177128941391967193421682956301776257154 (-29583314775253927877141/7750000000000000000000:ℚ) true)

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree8_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 true packedTree6_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3313805165087528894560410739470769080816779267781621482724883899291676801013549349301558396619926209450029157184680503290309141146062953791894641562587532953035899448520480243588403508754512327871745025242742162066322143921491656718433932551946368 (-59159346528325137220649/15500000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 true packedTree8_packet1 packedTree9_packet1

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree9OK_packet1⟩

private def packedTree11_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3314230381242281768243204869287567989529208247089220612872740276899383466656713112961145271721578178689642699092033219012105953071657407876811925739108228387828026261663140361371937158423879617066536207959210368115091798804445417441753529025208451 (-59166937911562094737641/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314242935863206469119495468613862812949168673256562340297269057154481189678194889810032316920755797988250420281986317086593124305039538927278682464925083873292454858851131364114286746000884559202096233022039730409128760045916967041372416805196047 (-59167162041076059351663/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314224364401133611058665359092579032442923250279869913367891610628805990752150631212720506605245639793460784790442158042202044182736364218113386165928229083490802907472733995749488552320079356883174500995647973224095811717832809048093411375939715 (-59166829746409222013589/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313980617217294357897790312344405640241510655411856065715531890742039264797555331084639838908810466372797924015881475797387461517836674884946554519686438986259476422081545442140727978662562947002592084632987739119835492079928743721347742599500054 (-59162479386738283811871/15500000000000000000000:ℚ) true)))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3313810348426873635418193548467900388526381617738384940903640453549605935661018333355630897584798185416803915840558052325519341505989423822606262851467450137315116251433756247475016067398177275669093934319041557403317090861759866707828060487245955 (-11831887832202690789557/3100000000000000000000:ℚ) true)

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 true packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3314239471621332855183932347965177099807082145318557014093858398789471309583325934139954083657509858469011032889954646094085532237818208895439415594803305127945145942092358457868719208039691403814179174550045996305134291705553667054838773219831938 (-11833419984910532857687/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314116582199089843031454327121142831098595851623011525197870304049447120288334922629706841748922249246069341342286725363965483571124954607450268033608202206136522454452794989895655953254036329061936480164588996677367594014156702092864695181803648 (-11832981103201596911491/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313434934004915745384431804138742295575139951740850353242088811614372783910268115721592906456064732779617370362832297899721420468929814174306630018248577286849723689870767501244511455177655061203192787140389518518478529834681619946054702936133762 (-59152738296385154499681/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313873876892505302396710057809360710802480624706073054748788016027491819258417574551293394026332380035132948750554058382437899111218072367192405442253462181812516700610867856630334958113032228397031982810703026690119813444752929120200484551414025 (-3697535773874870668997/968750000000000000000:ℚ) true))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3313981737235343750460638001311882788223891967065716353225795773095412679700122803113620870455306060520421228627838450520146143725211047743320658191693161338303449772895118108934650570828935601228106905780355159169242144751721685968371317482213651 (-7395312416804671227921/1937500000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false packedTree10_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313681884961314874957281267044256473498012846307682231755992640896773471899583404809134671371890201882418274300520704578463465130840145162156325938337156856853673476514089722912538774276581082357164668895286476828337734992068470979809684800663680 (-59157145728661864629783/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314026251441068937330929071688663110198235528726936554288800986345283469359124299181760730216570886568688325959378248160944982397077035746577562777238922168868999049450660534467901175416716167775899326426863345196958656617959641703659746993721472 (-3697705863361402387017/968750000000000000000:ℚ) true))

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree20_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 false packedTree18_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet1,packedTree19OK_packet1⟩

private def packedTree21_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3314240305123136767020639035111341427770490980988270751958730124456906376307937750512222624271233249505952408595019448472914610323885280127168600779391680482017704501313139703843643554350786106269618998240850182930099448515263878882893616082604291 (-59167114578728733494643/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314135492271270332161400932754862317541541460941285017772959265790844556379477536806440651882968253522786568273988038613269945285344590389759062331151017037873176219269801720757292543390823901253543649686249327045145395881396378356811888580763778 (-59165243134154646835969/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3312989166821305428092083172984585123266727002491443496256935853403726525033576255133946529893588876663113722972468099204006906709803391691195075070653396382217450135716524555090624518645235529552267587745875438114515804312478944099351895715893523 (-11828956247942644134901/3100000000000000000000:ℚ) true))

private theorem packedTree21OK_packet1 : packedTree21_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree22_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3314219754094279571038152621773979924972687278598770939926329848515182758164600373499220437477503824372949896840821852487410325249049999615268566912614403609402626512885840599332697051799609671136791147694960690397729915086857766972678380086833283 (-14791686864100427226999/3875000000000000000000:ℚ) true)

private theorem packedTree22OK_packet1 : packedTree22_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree23_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3314133773173799505862019695776532850324068530070125725382577207877171857908337974766759885164469676821590469526765208084351005102318252110923116488105720183185609337617193121520905296064788355706380979515529467036962589154617625779829145963352335 (-5916521345888701632529/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3314126922830847157944921514449468811673846937773073810956851680452139918960980779437571064653904539515122181351413553979944306259313339837322081535978105434941874027305098925372594057919313432587153960341510764058885564978081657051194913193353345 (-29582545175049037795919/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3314203136152060129340999358123168511509902670413158824867266406288629656117537416347927324295364952879408549824952495270980248544344781105704602014823264880663813899664521028739931871158822696802887841733747847440750386743444898021104254819250304 (-59166451341760264285353/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3313711995213988657545812204496510885335983793808644215049588499841702329283716952877035078117357484769315337503252804074450283270925852256707858566926230206702792069358386177226003283369989846950036222188912153207783660509658040241512920676110466 (-473261467292592062799/124000000000000000000:ℚ) true))

private theorem packedTree23OK_packet1 : packedTree23_packet1.check model_packet1 ((((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 true packedTree22_packet1 packedTree23_packet1

private theorem packedTree24OK_packet1 : packedTree24_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK_packet1,packedTree23OK_packet1⟩

private def packedTree25_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3313718428806038676748445480327610211611930913363188766371046714168884500969795533157113558508955536367280038277542842155886984913884703350101142433048010940998678915969593696967479728060061936740318495932025387471601336884218271788489251739754627 (-29578899333906959506857/7750000000000000000000:ℚ) true)

private theorem packedTree25OK_packet1 : packedTree25_packet1.check model_packet1 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree26_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 true packedTree24_packet1 packedTree25_packet1

private theorem packedTree26OK_packet1 : packedTree26_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK_packet1,packedTree25OK_packet1⟩

private def packedTree27_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3314231344978743234048767274737203863944035230551665597644139882363202590594471379728791569217596512636111454680150590490832553035966387953784562306037203223278146926222600348375505153454483999304426594948792078867334245469729065014703686759645314 (-29583477465346330438809/7750000000000000000000:ℚ) true)

private theorem packedTree27OK_packet1 : packedTree27_packet1.check model_packet1 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree28_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 true packedTree26_packet1 packedTree27_packet1

private theorem packedTree28OK_packet1 : packedTree28_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK_packet1,packedTree27OK_packet1⟩

private def packedTree29_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3313909639329287712542438845770742393742100027644930332037799044030295950112956735059299618024441277407122076466743399439766303606437725548477843875313131160888498442455009033416741847573903135377428475702190823275870769526728791383100808577437971 (-462196967338679016609/121093750000000000000:ℚ) true)

private theorem packedTree29OK_packet1 : packedTree29_packet1.check model_packet1 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree30_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false packedTree28_packet1 packedTree29_packet1

private theorem packedTree30OK_packet1 : packedTree30_packet1.check model_packet1 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree28OK_packet1,packedTree29OK_packet1⟩

private def packedTree31_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false packedTree21_packet1 packedTree30_packet1

private theorem packedTree31OK_packet1 : packedTree31_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK_packet1,packedTree30OK_packet1⟩

private def packedTree32_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3313622732380154183097214969298556181837557291717157586345446269992256649382758717831386750930830763108991953218014278042936554321095042355612625249037563158409111933106495051841656705278953762501763664339326384458619595817223848968429293591830656 (-59156089999828770985569/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3313959727578328906114309785622836668975271588585446478762401964673312143360902531095092445230285785972958759685446163332815568168199317058670749203523092320506965931359279109779357486609189203196643623914797371105576329241346553493953028336992384 (-236648424764899010629/62000000000000000000:ℚ) true))

private theorem packedTree32OK_packet1 : packedTree32_packet1.check model_packet1 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree33_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 false packedTree31_packet1 packedTree32_packet1

private theorem packedTree33OK_packet1 : packedTree33_packet1.check model_packet1 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK_packet1,packedTree32OK_packet1⟩

private def packedTree34_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 true packedTree20_packet1 packedTree33_packet1

private theorem packedTree34OK_packet1 : packedTree34_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK_packet1,packedTree33OK_packet1⟩

private def packedTree35_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3310389683069737087055608239622737152286866388160885080676431350148502934045401450939654618499675815400508540503178878343353755048763139043978192365160284875955556152132789169823792507017143847004165573634414199669722651405095465660939114809676043 (-59098371394022134033899/15500000000000000000000:ℚ) true)

private theorem packedTree35OK_packet1 : packedTree35_packet1.check model_packet1 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree36_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 true packedTree34_packet1 packedTree35_packet1

private theorem packedTree36OK_packet1 : packedTree36_packet1.check model_packet1 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree34OK_packet1,packedTree35OK_packet1⟩

private def packedTree37_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 false packedTree5_packet1 packedTree36_packet1

private theorem packedTree37OK_packet1 : packedTree37_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet1,packedTree36OK_packet1⟩

private def packedTree38_packet1 : ClippedChartTree 291 40 4 :=
  .leaf (decodeClippedLeaf 16 3309424227511264347881390180704069363484942166079730160178439093342259514566379799270636016144541728684784758069021534166051529677877671439602298258667500591203802636437019569201984930501882041088785226968613650267119933713325617016610001550967074 (-29540568583905076400673/7750000000000000000000:ℚ) true)

private theorem packedTree38OK_packet1 : packedTree38_packet1.check model_packet1 (((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree39_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false packedTree37_packet1 packedTree38_packet1

private theorem packedTree39OK_packet1 : packedTree39_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree37OK_packet1,packedTree38OK_packet1⟩

private def packedTree40_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3313861400412374682596193942494551345361405566892175741924143996503313072702825797411842375239330969188531129614894174786606509122200621442820311773100080494505451547578726795050602976745521803578126605884958091247930402608355533566254690143469858 (-147900876757021932267/38750000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3307559683975470041619994963785444652677066699280483510950634106668666976399838575446357286482615343591569392379320467301606742466789365462918722245487169218280860449894627650499668231461552379069803551124788894456432057966691900507952558235132194 (-11809569975647629328703/3100000000000000000000:ℚ) true))

private theorem packedTree40OK_packet1 : packedTree40_packet1.check model_packet1 ((((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree41_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 true packedTree39_packet1 packedTree40_packet1

private theorem packedTree41OK_packet1 : packedTree41_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree39OK_packet1,packedTree40OK_packet1⟩

private def packedTree42_packet1 : ClippedChartTree 291 40 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3313255887398620712151455986866643107912546939401249562702950334139160404310237120048527445238157024211443769792665478456099167942109432785501530999464163767682010828840257988925618080933199538151768358174505170281476616435324624046347373416562818 (-1848423144248801616981/484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3304116982914387716848343751934858938461085302891682524329267672518763525130635800439111446502213190582580388109454608529152364453795243594375263642194677275156573065799697745071196289904705813555265606428966446442983243979799101776291928818671746 (-14746597188974437734189/3875000000000000000000:ℚ) true))

private theorem packedTree42OK_packet1 : packedTree42_packet1.check model_packet1 (((tailRatioRanges (1/4:ℚ)).bisect 1 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree43_packet1 : ClippedChartTree 291 40 4 :=
  .split 0 true packedTree41_packet1 packedTree42_packet1

private theorem packedTree43OK_packet1 : packedTree43_packet1.check model_packet1 ((tailRatioRanges (1/4:ℚ)).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree41OK_packet1,packedTree42OK_packet1⟩

private def packedTree44_packet1 : ClippedChartTree 291 40 4 :=
  .split 1 false packedTree0_packet1 packedTree43_packet1

private theorem packedTree44OK_packet1 : packedTree44_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree43OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 (tailRatioRanges (1/4:ℚ))=true := by
  rw [show tree_packet1=packedTree44_packet1 from rfl]
  exact packedTree44OK_packet1

private theorem numeric310Positive0BoxG6S1Grouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1




private theorem physical310Positive0BoxG6S1Grouped4Support16 (p K : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet1.core.parameters.k:ℝ) (model_packet1.core.parameters.A:ℝ)
      (model_packet1.core.parameters.d:ℝ) X model_packet1.core.orders model_packet1.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet1.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((36981639/15500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet1.core.parameters.k := by
    change (1:ℝ)<(((3522239/3100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet1.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)=(12483305489017/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)=(12483305489017/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet1.core.parameters.firstTail:ℝ)+(model_packet1.core.parameters.secondTail:ℝ)=(568510896141/400000000000 : ℝ) := by
    change (1:ℝ)+(((2483305489017/10000000000000:ℚ):ℚ):ℝ)+(((432366728627/2500000000000:ℚ):ℚ):ℝ)=(568510896141/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (25/8 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12483305489017/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(25/8:ℚ)) ⟨12483305489017, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(568510896141/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(25/8:ℚ)) ⟨568510896141, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG6S1Grouped4Support16 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private def supportWords_packet2 : Array ℕ := #[974190922493185656152735075838724600387026478319424883972343329021458942993291331034417552303245804431582567567837144809134091843804919898293406635226393749174005862551970697244054255828301473292021259470607274801984782990317236431967994035484115238561531827978701158764080601366569817479268035398799945121540772838416664713121208929996433976230804221962956262401846703451097483605619395344828044020702095317855908,
  973613736915767605712900842825419712046512699150184259468774032743073715689328770023167645721239025481796602746932651647638121195843672608121844950812026149468034142551787651865946563981045455590392532695379247308814576528134672937436784043150305259366908191311343916702386334496679167273013736836991153823236470323239162962810865898658354705234727543905438869559766338232362017386497696931164621185763478238202819,
  971438684444164274913447291694933493343879138142626260299987315083351968974613720504078823919619460806662176673650705656097686533931510820683764442348155767269532060629602477517741039177309541546225198730532776273386168338561474837250280736488324376129529471637691446637062363202344472763888651801594904553766016942398641044844051343264338734942844968275392228514560538607618435940867996328917860781405587725992529,
  978915475079036058235791429166390180708220979270756807688949394948962808397161842865566346954258402469555886619008336732278113229862491207658467940682068966218402769849549164031306134512946810474471389767490804286911643945823455984596926539726196370456946631375208146789677676787955416088371065910877472115451361738925146929014005602842323380219739107941065448613349206030920133872725182986546244103935904285246166,
  979000631670148788982743678139841495619218199879179528155871335075682553046659818899626754480041149831084534711500093669417538841753287051929347390321401291339286818962626360857975800730496972867020267637675341830078761745527033525863537077302963691374101815074315344047599474712199630176025427534594858141247053329320652638964428739356770177873657175845902469333382590212713501520356540594922959325395317685735420,
  867524256642257756352086301279641856551635782331783216160876383296006664893875350926489203947618148970396255160362148338964085331245431832518491826563185666100323126587564028643050053200640704788507134519607964985954335593402298133720643403053444875855999897003023535302610982532491750892895233640650213123552975429828363380460465954453355013718223041980776157482320160765835523071177738563626265433064575425207907,
  979605376177515934418634734344067945261104242415566200890668536358725215671606287593507167172525763933550089701295523411959442212080143769262144712566840775999612093682111480128123246836282492787786647823130428071359131239301449034789802674305719249098734683947816165449547526336088357496178258685436865529984596206351131389595449232158617209439372750896367214902392772635435882263553031542237004449980364727320645,
  419888063688525948532953967340532631674891707882859747614749906594215050223587374395197426625010036343340526686432262998550329336192604409124494072843553191261368407646545469406797295868925127845226292024529300738847461884772873358749315763630303156094970500800224341702620614106120093995205987174625689092989004118021793354192619120092969152120941782639190967889980013304618287623384100432152162101555814714435797,
  977532408489832695114443911508539422222963952360404847275578099310963531306505946040415202641817015569589328048918451735887091675782265670773814294259287952442966093852770236363895532511827036649093023109765245932064575075417137850913766795313967710619778255469085699432861782355363566670770625632879685003791836185473960895490450515126123251433636451407839532228923461590526425127208328196185152609787907983953618,
  870520543225246351013568234727739062090294027271202311744985276060938247360965509468527809734228185804447661599959790483550759782366166696975438366891277123619046648782189111067398908052267959067184172352384170706718188250645212208339562784057595967908355688835284999329435462495477171284190543288950385047302341457880746504730144912104754413981298823535669768147961102985764246619150633577568860336798416421918587,
  978897817926421134264214158404076851828810068086894155877367695671715276239231816491199940692329584896889285230569461963785822454814509586765141485623187399549662868027615390313346372040079702006077277558218349392895204477064339191068569188564402416328592472862862919191429943786846095990102749901265938064263441463331583570445162368159529167712910176717878798719053245456497817700573958681904766364466087153099546,
  979994390801796604631613076802364454430306256766345398666253808773534522998737551739753502034411426045971075369516187043656571234968270364163407275552845635738596212768412910044299220576970688344480828135740003627650792973220625157205299086995074483986164054060191801352092778454179482182744964254577780812001874485415479865095669847861936050057992473062279442112556384147572552953688692673802994211685186076143174,
  973091103702420484084076856174763388431776145180286847374088810479442651766134485807951761666716936072087607950851567314708501485309430788405749045862552816968829791031144669224609095355381015214083621990370611152729316333739956422556533192646582319339321654652340478726825355537040838428012241600057832200327566473168215206639559559796837494669296955047870378485899089166698971993832601133785573559262537178919001,
  978862681759635500409976317560412735352917977230951777373352383927764224606134408051789658955391333299989283418811834196136624932886114518411298114932142967453296078496143409560818060834747773031889731890572183954810781428688566760407263510122127162419968833038757006407310205736361449079644182356695840088854099529098644372436609811405758701103307858116802008349437963105305543278281245866145594373557687111202155,
  978844518763921460726411191864783140541559280054914029200726669502328871839490584642154920542980841960933127307934989908373421120379180409394925099420711419261382120248387458409033918779236254494387589899875223113209131960675259220751807874786748523238523210661200044374436386111185460637328474713072904926829753870951946070792416791352697061347310006221685991852543391109494375317904392939156861021784254266782981,
  868981175292906219277721011192907604797125245614601557920895130038002014672466749301807444416809518569990995022248453861482275003384682666531420206071421880222217215745032054541042138357010306173472753851669844167737415386080063499301328953526659254450359348269673080128103186525453437810990702540996333958809519717681587521443975945301015265213022106928818346104176088318545428774987050849353539782759066252259547,
  866739256294894751654028852674435750771139418864809315970346490950607043580538066744524007015065107777835056326805161348821302864660883294024425007155230397453412350590972717097614721449264649567641058155793074060463812534497610563287492136526227864256767130196837950694098789886666993886213791607725197509270933256155482542252098172882402395045355865838123927685571895191221517021816432598045904437642049444666813,
  420702332894706231665463284533659922076990730063264199550564384281105085350752801000066273780171262679000918952813040068976398615665825623417196388008424597029740756775192227186368115836711817029294933735231411956370475599287783463340539641769365413280673327153853751319480254255829253302703731932902219514697473956201702004908006001888231668709672806117283300355816781899626481923848673633566183159582114874307102,
  865633238411150011534923572762677222189444163022373482132285771831733238970278953839362918204459496355843732689383854863316753398756751146348805923787321228802392371869211663407739432507057978033562373246838712912009915898976001352486006687894556557762525652768723844773086757748593170941858890827348103602748417873468777813096939941726033264757855166013484946189367332837102987458866836490891721937959871366157959,
  864161795902324936287753111820527362403375307678967253778389547466355701059870636532919076708953852850970138721998798674655547283179037777320577843778482282294686844348057291438622895049628487369412508001392306891943897567968846888749730682724741126128251481954538658028781724767313210019126812393563508337361174547547384055996196062212944338298468269595927623302144278091774288732311711904774868131120489073736006,
  422278360617389480108731514311707277430173568440915555964294951853482282356311668088802412699724154635783661022252334847457261085797378120129211447563731812056010794188861395553975591483062823193389048976511635880401664798572323617564089832923130918803459503978291521742314459856843428440722752043730112934618782442375225369356857200000629287321326154922376292390630628885915795768682852614811996279660204920609088,
  980997648191739364582277644773166533699531339084232360313510488562562549539419368117503622985769853729853550872040017835076823527464487176347207121428570145402575838756121175702775747954592429606814448714159141079571476833655794599545253928786586490948102502470131207534091781451865028955179197686727846560202255899842143583802532454786137687409603259605606244687260488877611721286320254869687356952655497701773533,
  980817005281695339185012575082723592856280699530340827474130110553774214857902071524905141755426195975144252141626406181678286728269730775139696870959721604181193815015532072191911278565253095052496086256868079050893295526208154238902463353719582422017326793335868631356193973002914192338078873906869673922150711231092797686371152128978427335295975141625447719224178385375627419782556989287971490945122888925530242,
  983437236509532547902133880586643059909555971622771750218096736953423947598587847579672922212973854708849095103789123411165577217905419725865709665662868458696718018398844298629738574166817738096043628582902717459498707265850467642395090493775070177952714131497008602601434827423743712542655746323629389529966192841918598396458071649096587314281945249816180509211213637976597926063639203273759531114368115637123247,
  424347185364639327192332239797862878561491113218547759647439164051091146252142751466737694207100638968090211044129172694142009437329875141220373740207763158438084804061211049773516800954590897682367758961698064509879101167043006803255574076393513284589605499244024889699641149546567429761791603979640151124086202327904743215416049398250225329080732598286323688953241817956649993749701493066282151328345621133863352,
  983900778979877930798265064703422033852623370808417670185367295848143850405109945903542155812654437394870310956095234032205151668036893478180729629927671936191066960097995888049268105509271005682127461177525933454445348285134640613137413317265007008936807684406109183367686542542611581048703362341084539978105747500679917798133798996907673229174342109970345738705630896341561030937865895205906265487415435761316660,
  978133206666718170319798341230627737330591574340423351276186811893579692430390658616819719360697553762068691585585695179791922798957682359186538232729696160839054117012918858028207906738035787725216747763704624405607208632323705195744836598647200748874280473740950680507611436549414100205120720016279994626870974317773098378219987396099533187906313599891490342148633785466022829853552392272034234256586844873149429,
  867723191542597601931884522628882077103904975780185645238999108850734725190096353346697932464402679128753423944094639249357544659951640435209272695682040110550730824663134605259624700496144945067117803158309159863060265020077219654749013055410947907772479634417877038881240750710958057360008299789606344944171581094460986104443435074142607174615197059727786608024680818933899765508826016510901160837994837886154065,
  976903424818483650881493693240544470025913612076585615929829961117444417667918980763281152203484771057154939964741226469027926184275013448573657870560150901200793263833867444270755201189984024515060925307437712403787356237650598456272419191593120769266708881458692947031020280256781183895146060194921530442241052352868666919522215584694903013915931638033638785216076531901113403874995332365969806843638128404911828,
  867245913643937704684960114328273096450211861405609246816676232995542999875784483471500148884777507783714653593967839188183867513492387412593765168138817496256285440575870079931582548117857781343497714041123906881559918237330992627851819656707854807150969956851857815303448485259298549145723256677938375393879057945120685003929841064840007941769006484573568627254381216107884280962291872160541805424902509104466722,
  989095890243211459316615068712818520866068079776423758333640863028741383063422625942380848675629239686168198190227049242040358775998282774154477743948690459349964241699554480319599210093124781213978287341374653935933355077544648396838424051892630950772403148088247925816179268095864650481156737992723031281908826639506125523869454393791098616086779927446412704800161594604382133176995214860379902407618496749875063,
  870079064986509782690592375724763515090416941754063008825626562768991746621356727166958287894535989693387294594627066428070486506119799125008251322793728774449686632909177286598745137601419685093371481903615192098241110087187495706737394428091807518345740947007818089582505120948343853466080162192791884473007729454677208729323118031166375235287328217226222547512714574868099914077218413178242869642058197942298025,
  983880447262594599442329498221770911108971274570923043321604672356304268915812283307746080410356842549374737394953351787541020671246077047854791539242874018813390222226306336422690707982490509615587258215961713120734224154733526099205010675149339356567113739116426497241716304270815991294605415012829789401165892520621221061515685862683453685285803464948820187531537802205985356921987094947315470664490957689576018,
  428718525083905661001953835008922011675067676029617110420236707823980927271725145389470536551620727893909683613920285367790843211123363370618499440924499947373806228315805319064478512494709713234584694608654981808258561314804951453914667091839074441406867854854362617120138580314106270485721531596527842146643253124000203961254694289268225722423500805542733495671815779704300409809820824302417248104363881006946424,
  988777920052789952546432344374461388790536953809739698644863782120663760236556136529603489441594402384687072213698117903968017929695931017892107436521235541316042978417075934839284046273242984397536351717185953335693979407679018758483829505439551446121925119763419953065976191576304578917238964815476545827670036064374685038892133957102486025455978841618680932061463725189980987911053021011025840764924446058252108,
  1009728016520843086119616606578679355744767236594137942508719513237404231414663135677637198398127713207135301098297836755208725944524341847740807181900295875754555062939297148403857853110783802312193957211008991516619941351978001062770845980159620544292104002731570797408611932040462011384328753007612273144606490256839996413893284976008527741132467120806551775246850686610729622283410335093687111783206368094940678,
  1002905831241837054427285442877057229757112906194072221540486052019538283352511054044822256975086485658881494235417562052874912059047830624480740206037708264828074585485839759723174573757500656842902033082168407497310183971602610777113208904072715279317126322876511729381617309612874911120922444451134503806322773720734734184513194913087731550757969650317830825805315253779493370712132876628606544582240196092898702,
  163424855670484952122328060307677410589832367956409235919104304799138911962731258069799277936120080668263484249110582986747199831791615979136328303496436692045168938831264915145502423683940709018382860757291086176230031805590986134448354334371263699453400791443832993377625359937859259]

private def model_packet2 : ClippedChartReplay 64 603 74 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP127D40N64 (by decide) (127/87:ℚ) supportWords_packet2[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4536743197/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(311909741183/312500000000:ℚ),(2342630883/125000000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(7535238163/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(127383027/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(1988932811019/2000000000000:ℚ),(11931621047/312500000000:ℚ),(63366479/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2494399935297/2500000000000:ℚ),(2342630883/125000000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4970579787757/5000000000000:ℚ),(11931621047/312500000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9969025338849/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(28774701/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31957121/39062500000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(998565670011/1000000000000:ℚ),(2310540787/156250000000:ℚ),(226633097/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4993026094231/5000000000000:ℚ),(1155284671/78125000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9973691385787/10000000000000:ℚ),(7093299219/312500000000:ℚ),(14373073/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1152111/6250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(9/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4993924621139/5000000000000:ℚ),(254559127/19531250000:ℚ),(226633097/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9973301322921/10000000000000:ℚ),(7092522609/312500000000:ℚ),(452127317/312500000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9982916220689/10000000000000:ℚ),(1292304279/78125000000:ℚ),(90613581/62500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4986648249579/5000000000000:ℚ),(3546605859/156250000000:ℚ),(226408213/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(849756449/312500000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(1250127821459/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(5/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(2495980740561/2500000000000:ℚ),(2310315903/156250000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9971566129181/10000000000000:ℚ),(7092522609/312500000000:ℚ),(1319724187/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(997484749891/1000000000000:ℚ),(1463729513/78125000000:ℚ),(2700474113/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(124720501633/125000000000:ℚ),(2925764263/156250000000:ℚ),(4011411413/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38988702607/39062500000:ℚ),(11714437903/625000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1996228401989/2000000000000:ℚ),(2925764263/156250000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4990356219911/5000000000000:ℚ),(2928573323/156250000000:ℚ),(226633097/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(57404791/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(13/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9960058431807/10000000000000:ℚ),(1162458891/39062500000:ℚ),(452127317/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(28356423/19531250000:ℚ),(-169246191/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(13/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(2490053398733/2500000000000:ℚ),(1162458891/39062500000:ℚ),(9280131/9765625000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(4991535853289/5000000000000:ℚ),(1292304279/78125000000:ℚ),(4649719/4882812500:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(13/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9959749882589/10000000000000:ℚ),(2324843739/78125000000:ℚ),(303645221/156250000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1247825749031/1250000000000:ℚ),(516905193/31250000000:ℚ),(304276897/156250000000:ℚ)⟩⟩,⟨⟨(13/64:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9949265867449/10000000000000:ℚ),(5480067507/156250000000:ℚ),(1764361/1220703125:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(10000115210387/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4999603924551/5000000000000:ℚ),(28356423/19531250000:ℚ),(453658517/312500000000:ℚ)⟩⟩,⟨⟨(9/64:ℚ),(19/128:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9983917393399/10000000000000:ℚ),(1219407363/78125000000:ℚ),(304276897/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(25/128:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1992426740521/2000000000000:ℚ),(445103581/15625000000:ℚ),(303645221/156250000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(3/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9999519221887/10000000000000:ℚ),(148999511/156250000000:ℚ),(148994739/156250000000:ℚ)⟩⟩,⟨⟨(19/128:ℚ),(5/32:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(4990574559479/5000000000000:ℚ),(682559301/39062500000:ℚ),(304197197/156250000000:ℚ)⟩⟩,⟨⟨(25/128:ℚ),(13/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(9957167845887/10000000000000:ℚ),(2424169573/78125000000:ℚ),(303500227/156250000000:ℚ)⟩⟩,⟨⟨(3/64:ℚ),(1/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2499646275883/2500000000000:ℚ),(57546537/19531250000:ℚ),(148994739/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9955077040149/10000000000000:ℚ),(10129903071/312500000000:ℚ),(452127317/312500000000:ℚ)⟩⟩,⟨⟨(1/32:ℚ),(1/16:ℚ),(0:ℚ),(1/32:ℚ)⟩,⟨(1999920779433/2000000000000:ℚ),(226854193/156250000000:ℚ),(14401209/78125000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(11/64:ℚ),(1/32:ℚ),(3/64:ℚ)⟩,⟨(1247111646243/1250000000000:ℚ),(160123937/7812500000:ℚ),(29741683/31250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(11/64:ℚ),(3/64:ℚ),(1/16:ℚ)⟩,⟨(1247053499197/1250000000000:ℚ),(1601188249/78125000000:ℚ),(304108011/156250000000:ℚ)⟩⟩,⟨⟨(5/32:ℚ),(11/64:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(2494184442587/2500000000000:ℚ),(160123937/7812500000:ℚ),(226408213/156250000000:ℚ)⟩⟩,⟨⟨(11/64:ℚ),(3/16:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(9969167285043/10000000000000:ℚ),(1945366489/78125000000:ℚ),(452505113/312500000000:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(1/32:ℚ),(1/16:ℚ)⟩,⟨(4964918909411/5000000000000:ℚ),(13735646327/312500000000:ℚ),(112786463/78125000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4998243384477/5000000000000:ℚ),(2012493561/312500000000:ℚ),(127703899/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(7/32:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9953351750869/10000000000000:ℚ),(5064460803/156250000000:ℚ),(10294659/2441406250:ℚ)⟩⟩,⟨⟨(7/32:ℚ),(1/4:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(9928119678027/10000000000000:ℚ),(1716790061/39062500000:ℚ),(657428343/156250000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(3/32:ℚ),(1/8:ℚ)⟩,⟨(4969213893149/5000000000000:ℚ),(74551623/1953125000:ℚ),(2693695061/312500000000:ℚ)⟩⟩,⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499121471169/2500000000000:ℚ),(4025429261/625000000000:ℚ),(102251547/125000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(3/32:ℚ)⟩,⟨(4989489590319/5000000000000:ℚ),(2342630883/125000000000:ℚ),(1321034663/312500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2012493561/312500000000:ℚ),(-3002415451/625000000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9941261859689/10000000000000:ℚ),(23842785259/625000000000:ℚ),(1995477289/312500000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1988949176487/2000000000000:ℚ),(23842785259/625000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996488037887/5000000000000:ℚ),(2012493561/312500000000:ℚ),(502688597/78125000000:ℚ)⟩⟩,⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9944653653991/10000000000000:ℚ),(2386584237/62500000000:ℚ),(4520943521/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(449788641/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(2204839591/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(35545842311/1250000000000:ℚ),(-13238387371/625000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(398758258517/400000000000:ℚ),(35580280273/1250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9938245791803/10000000000000:ℚ),(13258190279/250000000000:ℚ),(1133081093/312500000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(32993215679/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(20720345211/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(20720345211/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(24567583377/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(24567583377/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(2915879867/500000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2915879867/500000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(32993215679/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(65082621/1000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(65082621/1000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(90729303/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(90729303/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(65082621/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(28875737289/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(28875737289/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(19493509971/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(19493509971/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(83336718277/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(90729303/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(83336718277/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(83336718277/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(22876339/16000000000:ℚ),(361068447/625000000000:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(361068447/625000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(1610727431/10000000000000:ℚ),(1610727431/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(25640353671/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(25640353671/5000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(22876339/16000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(22876339/16000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(22876339/16000000000:ℚ),(22876339/16000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

































































































































































































































end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP51D16N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228489423879, 10228489423882), (10458591519709, 10458591519712), (10690292976015, 10690292976018),
  (10923580788939, 10923580788942), (11158442250702, 11158442250705), (11394864938647, 11394864938650), (11632836704849, 11632836704852),
  (11872345666245, 11872345666248), (12113380195244, 12113380195247), (12355928910800, 12355928910803), (12599980669918, 12599980669921),
  (12845524559547, 12845524559550), (13092549888872, 13092549888875), (13341046181945, 13341046181948), (13591003170664, 13591003170667),
  (13842410788060, 13842410788063), (14095259161883, 14095259161886), (14349538608475, 14349538608478), (14605239626902, 14605239626905),
  (14862352893343, 14862352893346), (15120869255708, 15120869255711), (15380779728490, 15380779728493), (15642075487826, 15642075487829),
  (15904747866757, 15904747866760), (16168788350684, 16168788350687), (16434188573003, 16434188573006), (16700940310911, 16700940310914),
  (16969035481378, 16969035481381), (17238466137277, 17238466137280), (17509224463652, 17509224463655), (17781302774138, 17781302774141),
  (18054693507512, 18054693507515), (18329389224364, 18329389224367), (18605382603902, 18605382603905), (18882666440863, 18882666440866),
  (19161233642542, 19161233642545), (19441077225917, 19441077225920), (19722190314887, 19722190314890), (20004566137600, 20004566137603),
  (20288198023867, 20288198023870), (20573079402679, 20573079402682), (20859203799794, 20859203799797), (21146564835414, 21146564835417),
  (21435156221932, 21435156221935), (21724971761759, 21724971761762), (22016005345219, 22016005345222), (22308250948514, 22308250948517),
  (22601702631748, 22601702631751), (22896354537023, 22896354537026), (23192200886587, 23192200886590), (23489235981043, 23489235981046),
  (23787454197615, 23787454197618), (24086849988461, 24086849988464), (24387417879045, 24387417879048), (24689152466552, 24689152466555),
  (24992048418352, 24992048418355), (25296100470513, 25296100470516), (25601303426351, 25601303426354), (25907652155025, 25907652155028),
  (26215141590178, 26215141590181), (26523766728608, 26523766728611), (26833522628982, 26833522628985), (27144404410585, 27144404410588),
  (27456407252105, 27456407252108)
]

private def supportGrid310SharedP51D16N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP51D16N64[i.val]!⟩

private theorem supportGridValid310SharedP51D16N64 : supportGrid310SharedP51D16N64.Valid (51/35:ℚ) (51/35:ℚ) := by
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

private def model_packet3 : ClippedChartReplay 64 33 7 4 where
  core := ⟨⟨(453871553/393700000:ℚ),(4607388153/1968500000:ℚ),(877/1250:ℚ),(487955411211/2000000000000:ℚ),(847263196463/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP51D16N64 (by decide) (51/35:ℚ) 55981230865848508421769507650779123280644603139859774288911444747787726784392556145270930261891042874262571819364921495603310828650567601910659992250741483017487852857676755935379895265216839136100931412615395672890569073590300957418054974026633725524615931602684842802296360716256107944325003578324898332748231089514745761281206279294035617852895030840365487639245856363239315502049115134872568997860382200559925979812682930581721011003207971480864494354017296607984733853042904261004559094232258649252380781187439279256788692261411432262871525039193435340060844628780280418819504887133787598906735335438413623474618088301930850697894586008973530332413571309286342715295629822934553021050528612851782201809626878505593501491186993085072784578786610522994134904816476659723123872365317989961036091744892314856306434523362001830462019026351302595265955686 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4273106903/1250000000000:ℚ),(2134570427/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769008007/50000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970158871411/10000000000000:ℚ),(3414576447/125000000000:ℚ),(4237611877/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2485125345217/2500000000000:ℚ),(3414576447/125000000000:ℚ),(1694755121/62500000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970095813457/10000000000000:ℚ),(34177293447/1250000000000:ℚ),(38132714297/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩],![⟨(3393355029/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3393355029/2500000000000:ℚ),(3393355029/2500000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩,⟨(122591265297/10000000000000:ℚ),(122591265297/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet2 : ClippedChartTree 33 7 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3395928743406054171185655637468588666131646977225485385299572830761823753351373752989441652988324829283140598159606795556385233760708659868157741241794324449255843633033603480250327774677512804614687872139616782108303957400277605326731342907003136 (-1539886388795014043562387/393700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 3400872529122475257990246315277305921402648823122309184709613190197862294445078502678997687163434660049462119346729297501397267944932381485542079005861775885674457934881955830950692711464308397420240374455331327832860693316576416580934352706818306 (-1542128168543188285502173/393700000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3398997176110159472348152280542172892944622763664556157224862768236219762924739810962305933725156665118381423658202538275390164377393707763595507774917117282971102393563703486670835711275194542371480802136531303441318480890155886921873294799491330 (-1541277782856717424772971/393700000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3398920077193278751496184217679082124950223059456806050916177354437896013446058652038289260621259678056017762973142069093347793299703742450663628838667841155796591842181979669314623466433889513072800211928273893895347707813247854588183885239152770 (-24081918708213541816959/6151562500000000000000:ℚ) true)))

private theorem cap_checked_packet2 : ∀ j,ClippedCapPowers.Valid (model_packet3.capPower j) (model_packet3.caps j) (127/40:ℚ) := by
  decide +kernel

private theorem support_checked_packet2 : ∀ j,((model_packet3.core.support j).witness).Valid supportGrid310SharedP51D16N64 (51/35:ℚ) := by
  decide +kernel

private theorem tree_checked_packet2 : tree_packet2.check model_packet3 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive0BoxG6S3 (p : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet3.core.parameters p X model_packet3.core.orders model_packet3.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet3.core.signs i (model_packet3.core.orders i 0))
    (bank : ∀ j,(model_packet3.bank j).eval (chartPoint p X)≤(model_packet3.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet3.core.orders model_packet3.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(127/40 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet3.core p (127/40:ℚ) (51/16:ℚ) (51/35:ℚ) supportGrid310SharedP51D16N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP51D16N64,support_checked_packet2,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet3,asRow,Row.eval]
    simp
  exact tree_packet2.sound ⟨hCore,cap_checked_packet2,bank⟩ ranges tree_checked_packet2




private theorem physical310Positive0BoxG6S3 (p K : ℝ) (hL : (127/40 : ℝ)≤p) (hU : p≤(51/16 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet3.core.parameters.k:ℝ) (model_packet3.core.parameters.A:ℝ)
      (model_packet3.core.parameters.d:ℝ) X model_packet3.core.orders model_packet3.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet3.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((4607388153/1968500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet3.core.parameters.k := by
    change (1:ℝ)<(((453871553/393700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet3.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)=(2487955411211/2000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)=(2487955411211/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet3.core.parameters.firstTail:ℝ)+(model_packet3.core.parameters.secondTail:ℝ)=(14134303448981/10000000000000 : ℝ) := by
    change (1:ℝ)+(((487955411211/2000000000000:ℚ):ℚ):ℝ)+(((847263196463/5000000000000:ℚ):ℚ):ℝ)=(14134303448981/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (127/40 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2487955411211/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(127/40:ℚ)) ⟨2487955411211, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14134303448981/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(127/40:ℚ)) ⟨14134303448981, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG6S3 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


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

private theorem supportGridValid310SharedP16D5N128 : supportGrid310SharedP16D5N128.Valid (16/11:ℚ) (16/11:ℚ) := by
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

private def model_packet4 : ClippedChartReplay 128 36 9 4 where
  core := ⟨⟨(60969263/52700000:ℚ),(613807863/263500000:ℚ),(877/1250:ℚ),(1214565751187/5000000000000:ℚ),(843002778081/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],(fun _ _ => true),
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) 26181233630121868163315708948464866227978875168297926647478324233037399883689761377893777731368440018684239367101168020403307924432620493197194481439976474408286812212755702005150078499562946171253540021746525353658120435377641838717156088747739065443295472006517554248115261736700131626494962819739574747478307353228050371288020487218844328036230913840277644149992044652517876611465986188650018445122221412719379321071803152381102562523068789875000669158969313600290550398123074376622121648425099158073010763137021393031160851064146683648628444514797997525548106283032604673965789996533900283388913802413826773026429235327679600949722130214961267804210041986086388212722333367880534466427709329744771001768407705288643537676904066303642851168781520516507281274857610998887643199595433964206379534824322037111973043415903681725480850565888894754609400037252681195650653089966967704613931594411899611419630521476128279320883439803636 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2073592887/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2352753833/156250000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994142128929/2000000000000:ℚ),(16733354171/625000000000:ℚ),(4113261213/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(62547765509/1250000000000:ℚ),(165737137/50000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4970799710133/5000000000000:ℚ),(16733354171/625000000000:ℚ),(4153060699/156250000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9970650310221/10000000000000:ℚ),(16748437777/625000000000:ℚ),(7467549361/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩],![⟨(6612575913/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6612575913/5000000000000:ℚ),(6612575913/5000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩,⟨(24097044147/2000000000000:ℚ),(24097044147/2000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet3 : ClippedChartTree 36 9 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3421126622962347489178300619120335373511407889870276356759103589039294393185878259194918451877157784781723453825496029544250444748648189625848207550483363455642167063055003604198331583760720858813027848075479454544904667070263327224510032233894144 (-207655989996903543162033/52700000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3421244537420697775531738460629608612535266514310793889884869612260088845542186712063478792756644699819485128003997256990064150086839491111786693918828303272192637476957611642954229339793075906961232545167553740247802829460063370465134759908217090 (-1038315751110027507316217/263500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3415139162752523724809786336230611920335719114082782911452873535044390322714481478760281645170159811985570533594173362793569289238308053855151106058370158135765593149568813308420705787984712323673504479236702792179090613996567109625100370271015170 (-1036462806018795856353677/263500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3420730735652326637933941824616446786610812011339176390798277767867898189226868351588495794973239303574595741568089952765250023084907997777727541718557365164939782784015661635463164099611628328096969689683186720636377818416132102064502649789440130 (-129769977126427863909009/32937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3421822414640260306815357958666955655257628071616499752766070320977273869535706488758313215058934404588327956275784421563740401371039571203509020585435077873630922671394051319844574977861171126882230927883313678929727079634435553420560373180535047 (-1038491117294056874412833/263500000000000000000000:ℚ) true)))

private theorem cap_checked_packet3 : ∀ j,ClippedCapPowers.Valid (model_packet4.capPower j) (model_packet4.caps j) (51/16:ℚ) := by
  decide +kernel

private theorem support_checked_packet3 : ∀ j,((model_packet4.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked_packet3 : tree_packet3.check model_packet4 (tailRatioRanges (1/4:ℚ))=true := by
  decide +kernel

private theorem numeric310Positive0BoxG6S4 (p : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet4.core.parameters p X model_packet4.core.orders model_packet4.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet4.core.signs i (model_packet4.core.orders i 0))
    (bank : ∀ j,(model_packet4.bank j).eval (chartPoint p X)≤(model_packet4.bank j).bound)
    (ranges : (tailRatioRanges (1/4:ℚ)).Contains X model_packet4.core.orders model_packet4.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(51/16 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet4.core p (51/16:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked_packet3,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet4,asRow,Row.eval]
    simp
  exact tree_packet3.sound ⟨hCore,cap_checked_packet3,bank⟩ ranges tree_checked_packet3




private theorem physical310Positive0BoxG6S4 (p K : ℝ) (hL : (51/16 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model_packet4.core.parameters.k:ℝ) (model_packet4.core.parameters.A:ℝ)
      (model_packet4.core.parameters.d:ℝ) X model_packet4.core.orders model_packet4.core.signs)
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (((1/4:ℚ):ℚ):ℝ) X)
    (hEscape : (41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X≤0) : False := by
  have hA : (model_packet4.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((613807863/263500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model_packet4.core.parameters.k := by
    change (1:ℝ)<(((60969263/52700000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model_packet4.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)=(6214565751187/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)=(6214565751187/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model_packet4.core.parameters.firstTail:ℝ)+(model_packet4.core.parameters.secondTail:ℝ)=(1764392132317/1250000000000 : ℝ) := by
    change (1:ℝ)+(((1214565751187/5000000000000:ℚ):ℚ):ℝ)+(((843002778081/5000000000000:ℚ):ℚ):ℝ)=(1764392132317/1250000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (51/16 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6214565751187/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(51/16:ℚ)) ⟨6214565751187, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1764392132317/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(51/16:ℚ)) ⟨1764392132317, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Positive0BoxG6S4 p hL hU X chart mainPos ?_ (positiveTailRanges ⟨ordered,by intro i; fin_cases i <;> rfl⟩ tails)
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
  · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg] using hEscape)


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem positive310Goal0Off10MinRecoveredChunked (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X (positive310Order false))
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X := by
  by_contra escape
  have hEscape := le_of_lt (lt_of_not_ge escape)
  by_cases hHere : p≤(25/8 : ℝ)
  · have below : (31/10 : ℝ)≤p := ha
    apply physical310Positive0BoxG6S0Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((112769/100000:ℚ):ℚ):ℝ) (((1204569/500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(31/10 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(25/8 : ℝ) := hHere
  have hAbove : (25/8 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(63/20 : ℝ)
  · have below : (25/8 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG6S1Grouped4Support16 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((3522239/3100000:ℚ):ℚ):ℝ) (((36981639/15500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(25/8 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(63/20 : ℝ) := hHere
  have hAbove : (63/20 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(127/40 : ℝ)
  · have below : (63/20 : ℝ)≤p := le_of_lt hAbove
    apply Hlawka310.positive_310_box_0_off10_min_middle p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((74512619/65100000:ℚ):ℚ):ℝ) (((256391473/108500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(63/20 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(127/40 : ℝ) := hHere
  have hAbove : (127/40 : ℝ)<p := lt_of_not_ge hBeyond
  by_cases hHere : p≤(51/16 : ℝ)
  · have below : (127/40 : ℝ)≤p := le_of_lt hAbove
    apply physical310Positive0BoxG6S3 p K below hHere X ?_ failure cut ?_ hEscape
    · change OrderedChart p (((453871553/393700000:ℚ):ℚ):ℝ) (((4607388153/1968500000:ℚ):ℚ):ℝ)
        (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
      apply orderedChart_at_frame310_of_constants (a:=(127/40 : ℝ)) (by norm_num) below
      · norm_num [frame310K,affineFrameK]
      · norm_num [frame310Q,affineScalarQ]
      · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
    · convert tails using 1 <;> norm_num
  have hBeyond : ¬p≤(51/16 : ℝ) := hHere
  have hAbove : (51/16 : ℝ)<p := lt_of_not_ge hBeyond
  have hHere : p≤(16/5 : ℝ) := hb
  have below : (51/16 : ℝ)≤p := le_of_lt hAbove
  apply physical310Positive0BoxG6S4 p K below hHere X ?_ failure cut ?_ hEscape
  · change OrderedChart p (((60969263/52700000:ℚ):ℚ):ℝ) (((613807863/263500000:ℚ):ℚ):ℝ)
      (((877/1250:ℚ):ℚ):ℝ) X (positive310Order false) (fun _ _ => true)
    apply orderedChart_at_frame310_of_constants (a:=(51/16 : ℝ)) (by norm_num) below
    · norm_num [frame310K,affineFrameK]
    · norm_num [frame310Q,affineScalarQ]
    · simpa only [Rat.cast_div,Rat.cast_ofNat] using chart.1
  · convert tails using 1 <;> norm_num


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.DiagonalCutoff6

theorem solution (p K : ℝ) (ha : 31/10≤p) (hb : p≤16/5) (X : Matrix3)
    (chart : PositiveOrdered p (frame310K p) (3*frame310Q p) (877/1250) X ![![0,1,2],![1,0,2],![2,0,1]])
    (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K)
    (tails : SmallPairTails (1/4) X)
    : 0≤(41/50 : ℝ)*X 1 0+(-1681/2500 : ℝ)*averageOffDiagonal X :=
  HlawkaSchatten.MiddlePrimal.positive310Goal0Off10MinRecoveredChunked p K ha hb X chart failure cut tails

#print axioms solution
