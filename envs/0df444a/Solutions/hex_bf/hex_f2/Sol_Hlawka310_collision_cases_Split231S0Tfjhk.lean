-- Prove2me | solution 1 for Hlawka310.collision_cases_Split231S0Tfjhk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-03T17:54:31.358743+00:00
-- url     : https://prove2.me/submissions/61764276-1a6a-45c9-8b8d-fb4c09be9423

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

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP249D80N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231063560610, 10231063560613), (10463816071566, 10463816071569), (10698244006902, 10698244006905),
  (10934334149981, 10934334149984), (11172073581951, 11172073581954), (11411449670808, 11411449670811), (11652450061005, 11652450061008),
  (11895062663576, 11895062663579), (12139275646751, 12139275646754), (12385077427024, 12385077427027), (12632456660648, 12632456660651),
  (12881402235532, 12881402235535), (13131903263512, 13131903263515), (13383949072982, 13383949072985), (13637529201857, 13637529201860),
  (13892633390848, 13892633390851), (14149251577042, 14149251577045), (14407373887755, 14407373887758), (14666990634651, 14666990634654),
  (14928092308118, 14928092308121), (15190669571874, 15190669571877), (15454713257799, 15454713257802), (15720214360984, 15720214360987),
  (15987164034973, 15987164034976), (16255553587204, 16255553587207), (16525374474626, 16525374474629), (16796618299492, 16796618299495),
  (17069276805313, 17069276805316), (17343341872969, 17343341872972), (17618805516965, 17618805516968), (17895659881833, 17895659881836),
  (18173897238661, 18173897238664), (18453509981757, 18453509981760), (18734490625431, 18734490625434), (19016831800891, 19016831800894),
  (19300526253254, 19300526253257), (19585566838662, 19585566838665), (19871946521495, 19871946521498), (20159658371686, 20159658371689),
  (20448695562123, 20448695562126), (20739051366145, 20739051366148), (21030719155117, 21030719155120), (21323692396088, 21323692396091),
  (21617964649529, 21617964649532), (21913529567139, 21913529567142), (22210380889727, 22210380889730), (22508512445162, 22508512445165),
  (22807918146385, 22807918146388), (23108591989487, 23108591989490), (23410528051844, 23410528051847), (23713720490315, 23713720490318),
  (24018163539489, 24018163539492), (24323851509988, 24323851509991), (24630778786824, 24630778786827), (24938939827801, 24938939827804),
  (25248329161969, 25248329161972), (25558941388118, 25558941388121), (25870771173317, 25870771173320), (26183813251505, 26183813251508),
  (26498062422105, 26498062422108), (26813513548694, 26813513548697), (27130161557700, 27130161557703), (27448001437143, 27448001437146),
  (27767028235401, 27767028235404)
]

private def supportGrid310SharedP249D80N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP249D80N64[i.val]!⟩

private theorem supportGridValid310SharedP249D80N64 : supportGrid310SharedP249D80N64.Valid (249/169:ℚ) (249/169:ℚ) := by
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

private def supportWords : Array ℕ := #[297097915736810315088789272914595522326898023212261031437903095878742442761159000542366375580823968990057940626716776444497804803691099021766907468984592027909208998142830110671944986159165237373458711511097974031638802380312020473934185727350337593837851977860610572261785891669691749875404079686577109252327534480238677771960435636855961246445760868302752426385191250761138696051691053579382972555760348621880556,
  639230087504798262125521458682567023000180820947212294003209248605486463788867408966000999122114570816333742228164601358919902430150213394669976854462053373427345232339372618698130567312246756809811623181064489404182728904789843345028830175858354344343021750833372286999969442504203054689222115520837329229238594645015039302022795341853743939528230669698437578817300149204482179491342303160220674509606113594333610,
  456732751067779649151684723415791696212993326633105816655643770195784665930715397041321346409953860683072887401836587331185018961083236172322614061546877163527744690551380547637709055006326184448982890100899162414269225430713339820413569553156905508840041189835651573388355867508145826304649393806938439702608510187088943480708553742213376072912231885950004172616911608106537755611498945977719822243355966479308259,
  81493497344193030966097683865937655349187626005323244805395578571492431163603870709195717349492297289808957510737459342614223021975348888516205498389909045865222576577768330374261150203218343455275057463633601721107589910829827011732091902664315372097275044095407168554076586084882468731538176895938139015978635688336515741519518801047075241150175618258232406251340077544256361941233384962575815213873944764961566,
  621933593069780180374193038788381962861665132473698433950156111641486125087072076848379465470488577043062290497349902569862516914417778394662996059018596993023605665778677822489210225376301870663866462251718351790189676863894898136366330270007693508192527425451036697499261152141974994142886179149733350308886989639331703147888927849197567684457544711045661285240467991915857278292153552597380973467737011862973583,
  122387148403298054806611452762131923647899572241576519857444823009818098915987875283111907621323578006330308661093848555785097608141856340480073024901894870674228514298960447558387953040656177015370323376507649015713241010279488573656084874151819678810220627437115425509988881528846700592372656934874268085967562147456793111980871536399449505864705456759089584775053736826678721721897362275177025686253087771077366,
  9657886410389460987047987765803565430461570272803164853820541240774456805885362835426668059403543316558743918805353413163921877149645161308580883414460250623389465422866370876903176012599727528189845463217003758061131891165771731746554554378282005262579084165006077123128036915094351139638409064304619573744712948359478972687382227534777098771695619286735730924799852968554683110613229462]

private def model : ClippedChartReplay 64 111 18 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,0,1]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP249D80N64 (by decide) (249/169:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 111 18 4 :=
  .split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2688309909315930066786250136631367254216354919784183378531037447981988749166242678994445699639516114867247395636396878862742967481267109837810089674922526602109139361044993674839203154794337505904157564084934061695998078381127323060166595262185728 (-93904750785239349969/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2231528989147439104928168877030121280061112913597445775675474182463948355790209424639338642011684980946349847566086139436167574627421427412059992717643574543268156345733382582731558870191358048220355929342709652310858302608182610540883383382696065 (-4637290266118779/1250000000000000:ℚ) true)))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 760644682817229584632419920196756086681034250737146974224939485594917078154831844279703185192821150794692073705516241023643221369657755852133389952801002202877169686941679026091544467356728971871290837108279969521182409664802254777668668459671808 (-11768967183138578133/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622114483682533751064812595046189858776520530448240552403122306075589931225042524960356197015053996019724446350298884408486596295642302494328704274259192984466680287951941140099648567104912201800853102708890685459741989876513814615768652118290688 (-1879302008405329580817/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1561548622072441053117790869642474315726350356843389918840138333684250869227779969184910805658020459340745314772303026980234527905361848140468199843328265119925986501855690745326607127173694448706308024618276593102987874529243785781620279292768512 (-1871752001457190228557/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2879456357113844341040001237480158314937129494638843866128736114280895369294232955749524314473627975124279946949071487386114396557691261854597534713530755421219060909986865849085626426816006572922642169381527337177653038823658731282481975056564480 (-234561271759478744763/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 642815997012074843443761393590695328066802768724553847967765994214718092740172148541669679854222041850180874987771251837241785322991812919409099830915120504814871780493953665940152676970273169505852778838640792293499378111218438956264973649854731 (-941153823111635142327/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 497417988783276188942375579254643947929902305344219831490752247313120789419053314976753830038716813903575014003502535263171274983662158189544164925984149973548428146493307727843925899729053635628117617001171085221978848218462425163867277190369547 (-9411007483464251223/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 553347157997899628904230033933452484953449144154982113778809272214449279098523779768221435099016564122339834717857729659985817672103714816699188719831966281762733638618284501320095585687299996128873882865058849792597866748545087524149643215339786 (-23537526460364803887/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 876398313787190095481311862839276146696130931525489729565457393073580223592995157198990862487029396459683713272745599089893611145917916022543246646715887303523630798302661301546071907232803942600548616692040344583592421013952332770247780577411339 (-376130345707450134609/100000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2421269918481241913353639586490370757425026439333970209834765503313619868893826310843600116353216709411978035920166550924449880258840603745161461141390338317211704955894696018987022551304367849600601423620718102148610786367428995676881455265276034 (-936348377503831131/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2375662132341569191315374422892899290332960929020600604818277088807593118056580223805997709852287840232184754048493666044888992206877002490432664945160074120850334836515510769427341910591596455385202843145615134584179791034237351007052776209412226 (-467109718180268220753/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1992119426837408913360705365263008423687995500587929584853194734693820048579028470080747849728395553900052436388671362237126478669674084903929432301038660720764674255459802198988000233604974417019080285565529971611779262919281906771274275111469186 (-46474970280710784987/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2114736971211145973175002826176768418400276685271109306373939355801820727425411281999130077696984646581661349086253878863370694582782932000233205834436073743679830829764150321791271899553425377381028918037775150277894672187921516435478061304557698 (-18714300752147172531/5000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1010469449249035932087156571369357733759930296738594184444570659299178270519707748648649522030886762778925413222493272385480445954154415228583791497279588626225909844354318233629251560605802278456064424520632596804906642998511708144241264934469903 (-467471655909350014719/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1328690800693617325449804385152916607384683955515966228869524211378496563785918458346624293840729436579768956755349068219131940410797262512372731197936914729367097915103796978290680141927737145661223488549012525769049896762747894328163909989716239 (-93953432227111575927/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2042587127574464105045515589844031309092626680576044526432280313645275385029189842553090117439610318260305145138923323663763956581969166404489674951317173942325376432282794222390921800087258094228688714762258621815604827571226448206156057842212994 (-47018285028348568491/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424361674538312077072576677107797929998567604277840208174023120301539323286717966663833716155833163906172778614398771645554612009226713328198176548626599007605072711931345516628810701938675941559828642981425614306319693197670426989945302471020815 (-58734738432861874101/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1306706148732961085367206931368879341017596018553790489814805598313490942188834621302614931037882392552450042998954441055302693023323927114409020110895764808566669708034915789167130172050758045026179752172585108612061439687571081660187428227670287 (-1878789365208731189061/500000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤111) (j : Fin n) :
    Fin 111 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem supportThrough111 : ∀ j : Fin 47,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP249D80N64 (249/169:ℚ) := by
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
  by_cases h111 : j.val<111
  · let offset : Fin 47 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough111 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 111 18 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 2688309909315930066786250136631367254216354919784183378531037447981988749166242678994445699639516114867247395636396878862742967481267109837810089674922526602109139361044993674839203154794337505904157564084934061695998078381127323060166595262185728 (-93904750785239349969/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2231528989147439104928168877030121280061112913597445775675474182463948355790209424639338642011684980946349847566086139436167574627421427412059992717643574543268156345733382582731558870191358048220355929342709652310858302608182610540883383382696065 (-4637290266118779/1250000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 111 18 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 760644682817229584632419920196756086681034250737146974224939485594917078154831844279703185192821150794692073705516241023643221369657755852133389952801002202877169686941679026091544467356728971871290837108279969521182409664802254777668668459671808 (-11768967183138578133/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622114483682533751064812595046189858776520530448240552403122306075589931225042524960356197015053996019724446350298884408486596295642302494328704274259192984466680287951941140099648567104912201800853102708890685459741989876513814615768652118290688 (-1879302008405329580817/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1561548622072441053117790869642474315726350356843389918840138333684250869227779969184910805658020459340745314772303026980234527905361848140468199843328265119925986501855690745326607127173694448706308024618276593102987874529243785781620279292768512 (-1871752001457190228557/500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 111 18 4 :=
  .split 2 true packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 111 18 4 :=
  .leaf (decodeClippedLeaf 16 2879456357113844341040001237480158314937129494638843866128736114280895369294232955749524314473627975124279946949071487386114396557691261854597534713530755421219060909986865849085626426816006572922642169381527337177653038823658731282481975056564480 (-234561271759478744763/62500000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 111 18 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 111 18 4 :=
  .split 1 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 642815997012074843443761393590695328066802768724553847967765994214718092740172148541669679854222041850180874987771251837241785322991812919409099830915120504814871780493953665940152676970273169505852778838640792293499378111218438956264973649854731 (-941153823111635142327/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 497417988783276188942375579254643947929902305344219831490752247313120789419053314976753830038716813903575014003502535263171274983662158189544164925984149973548428146493307727843925899729053635628117617001171085221978848218462425163867277190369547 (-9411007483464251223/2500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 553347157997899628904230033933452484953449144154982113778809272214449279098523779768221435099016564122339834717857729659985817672103714816699188719831966281762733638618284501320095585687299996128873882865058849792597866748545087524149643215339786 (-23537526460364803887/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 876398313787190095481311862839276146696130931525489729565457393073580223592995157198990862487029396459683713272745599089893611145917916022543246646715887303523630798302661301546071907232803942600548616692040344583592421013952332770247780577411339 (-376130345707450134609/100000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 111 18 4 :=
  .split 0 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 111 18 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2421269918481241913353639586490370757425026439333970209834765503313619868893826310843600116353216709411978035920166550924449880258840603745161461141390338317211704955894696018987022551304367849600601423620718102148610786367428995676881455265276034 (-936348377503831131/250000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2375662132341569191315374422892899290332960929020600604818277088807593118056580223805997709852287840232184754048493666044888992206877002490432664945160074120850334836515510769427341910591596455385202843145615134584179791034237351007052776209412226 (-467109718180268220753/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1992119426837408913360705365263008423687995500587929584853194734693820048579028470080747849728395553900052436388671362237126478669674084903929432301038660720764674255459802198988000233604974417019080285565529971611779262919281906771274275111469186 (-46474970280710784987/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2114736971211145973175002826176768418400276685271109306373939355801820727425411281999130077696984646581661349086253878863370694582782932000233205834436073743679830829764150321791271899553425377381028918037775150277894672187921516435478061304557698 (-18714300752147172531/5000000000000000000:ℚ) true)))

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 111 18 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1010469449249035932087156571369357733759930296738594184444570659299178270519707748648649522030886762778925413222493272385480445954154415228583791497279588626225909844354318233629251560605802278456064424520632596804906642998511708144241264934469903 (-467471655909350014719/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1328690800693617325449804385152916607384683955515966228869524211378496563785918458346624293840729436579768956755349068219131940410797262512372731197936914729367097915103796978290680141927737145661223488549012525769049896762747894328163909989716239 (-93953432227111575927/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2042587127574464105045515589844031309092626680576044526432280313645275385029189842553090117439610318260305145138923323663763956581969166404489674951317173942325376432282794222390921800087258094228688714762258621815604827571226448206156057842212994 (-47018285028348568491/12500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1424361674538312077072576677107797929998567604277840208174023120301539323286717966663833716155833163906172778614398771645554612009226713328198176548626599007605072711931345516628810701938675941559828642981425614306319693197670426989945302471020815 (-58734738432861874101/15625000000000000000:ℚ) true)))

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 111 18 4 :=
  .leaf (decodeClippedLeaf 16 1306706148732961085367206931368879341017596018553790489814805598313490942188834621302614931037882392552450042998954441055302693023323927114409020110895764808566669708034915789167130172050758045026179752172585108612061439687571081660187428227670287 (-1878789365208731189061/500000000000000000000:ℚ) true)

private theorem packedTree9OK : packedTree9.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 111 18 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 111 18 4 :=
  .split 0 false packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 111 18 4 :=
  .split 0 true packedTree6 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree11OK⟩

private theorem tree_checked : tree.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  rw [show tree=packedTree12 from rfl]
  exact packedTree12OK

private theorem numeric310Collision231S0CompactSplitPartTfjhkGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (249/80:ℚ) (249/169:ℚ) supportGrid310SharedP249D80N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP249D80N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(249/80 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,2,1],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,2,1],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).Contains X (![![0,1,2],![0,2,1],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision231S0CompactSplitPartTfjhkGrouped4Support16

#print axioms solution
