-- Prove2me | solution 1 for Hlawka310.collision_cases_Split200S1Te
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:23:21.379228+00:00
-- url     : https://prove2.me/submissions/e41b366b-001b-41d2-a835-60567b7780c5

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

private def supportWords : Array ℕ := #[576572174304036107755500370497501508196666931465251718749698223223169818058191662748676724380045534634273142954773245681491049200000047172743221573644095161493119608712134438694585627708581435504276658112250482218979581281636225911061777654437939882618089111625990931153566929734519195679886402302282111038819503101554448370546439684386458162649048071006632322801283349067281609676735051187586171786918958510116773,
  616818653944289642086696949590996469859753369855779302111914492916338285726187252378991379108304307708539170896258087105631522197180888901291519169187310605148327901450138775635513909413586624465245913809989785258198306476625457065231312573079634506735215422275971832228141190485907292162987287297278117158249151825245072519233739457943589629692211527063758974672009072743210979332435957008404182093741964904584322,
  845704651381616761261393435202137489715836569385342193135068799725188416378163087309099412913720966358750035714114110169934345401088884449572424405286959272139257340388283890015604253798000240473558926967928103315406806959601281133670504706037002213914521022949865972218266245183477402020887983163026420985557351588913697176896672724205489690465541201528594817433072497517773426834022619895729440240532950431662086,
  637547556970328834521948411454580198591345245639757837834771286289134312212296276966956551412750680925320309188236068797037011593539360747359922159034821785673226428226092968970566380801505613018864026042937059169954034044707273689960797401594744184953232050068497063804806861829105352115331118725226505843254537272621704321983932331314431080114342980660860546850548383043246114035088285067418758828160508665215053,
  712969409389959275563837013697494132102958809079429472815659300543883381600276735948534132325573117081342985008220142860574362555558259628996709532643521862807229146157087378268777739536267737651307712991774014710766916729072979921883018512888514937955995760077316955833959188209521301670401489450670430330698455517149635732584427894924706569231830916871277586463491893403864093052104295310536794533281957085513730,
  710749054962857863089115611879007666940922725167937152102521812992015152456793652915539095142434920179324334839685529830919938581564066049175639317385393595602396864102476317529264504617184960252629082018278942122502798031084459749102668162681684211907294139792512326090417149904917952977808047906029414723861715995665905942015444183442482888759575154952153155765583988871141891351421659506215202262454940060241168,
  712394782979246193412326980006896366594752419395907341940521654805554737083081506363193770618635482611450955274904131938448061985814317755772348871980748253293201028175389408423888353829223673760148679937543576145725064104699218551063946007167808945292891017743164031401833736316161556624016452010979327987900639530321894650710438462869432587540421130611804129896123350562098648117603586031213771590265436239336212,
  726648780294094279339639605697580872130969214079170862910257771150034191981430730127039920317675480955091514658812428325558097329291178561068780444840747265909731977619293743706145077249925891869613701407811077226179229054883877686582098317186284454806163529108406120992393279671844749041428492705918000269897421801570551601807946897688256159914639537665906430369261357619824068675634152584277022218731506988142288,
  602099989900916498048262484691872544455012620019282311811240320848354464118500671002094386988217799336452284471429688437817801794516353000116737419855804548929654338980714387470566525582192052279549676962709291038418708971464990353832623121713113355644372171064041483513150806143722148481987425904605856007507452772327150018060520708133377131743041502097501640288920770619315461255389272320163141015058511470741336,
  678334361835920492199495168346159549554572807982173848315947030833622792724798343067743729900068080298573892205170455510573316385190171379352150500452224949339888459867203567297186309527150165132304220035132598746831003337833673569806572700284459599910475829503416356992664997166230042453454479240845440678061136603900086557891651518232068875783272488714142839839289813018474489887872822288677334242874831719366781,
  125209879899981711998203976731566889280428104518106209213030405737971457090345623564668246461226235798884146863714346152259514691702597074763297335450297857579964069946192277989118183782134807515262609494845515197220070833221887160115924630628888924675149971142348752978421419071177953701495138779283211370517770792965120728887353105172563189834763353930712062802]

private def model : ClippedChartReplay 128 174 25 4 where
  core := ⟨⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N128 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(4011702347/250000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4746728884449/5000000000000:ℚ),(546659254573/2500000000000:ℚ),(19887659933/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(973553671007/1000000000000:ℚ),(304580313401/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(666645432361/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(318521574309/500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2461349536209/10000000000000:ℚ),(42795567639/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(344697336871/5000000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(37314200201/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4126287366729/5000000000000:ℚ),(65762106293/156250000000:ℚ),(25049402239/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4261469141503/5000000000000:ℚ),(393689468341/1250000000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4341309625557/5000000000000:ℚ),(149491738931/500000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(6973969940997/10000000000000:ℚ),(658504232347/1250000000000:ℚ),(61098784669/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4114022568767/5000000000000:ℚ),(1058326099669/2500000000000:ℚ),(40203697613/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3996654377497/5000000000000:ℚ),(65762106293/156250000000:ℚ),(284315380703/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(66122901403/80000000000:ℚ),(2013702761249/5000000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(527121500857/625000000000:ℚ),(2013702761249/5000000000000:ℚ),(43736028563/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(7227791931497/10000000000000:ℚ),(633122033297/1250000000000:ℚ),(6050960643/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3579740796891/5000000000000:ℚ),(2013702761249/5000000000000:ℚ),(298628512549/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1518146796743/2000000000000:ℚ),(2013702761249/5000000000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(149491738931/500000000000:ℚ),(81859240767/312500000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7048878598757/10000000000000:ℚ),(71394701679/156250000000:ℚ),(265472543203/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3930830838097/5000000000000:ℚ),(71394701679/156250000000:ℚ),(260017393927/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2877560714479/5000000000000:ℚ),(71394701679/156250000000:ℚ),(962197476339/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(126914436931/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(126914436931/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126914436931/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(140820384783/1250000000000:ℚ),(140820384783/1250000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩],![⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(1010143301691/2500000000000:ℚ),(1010143301691/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 174 25 4 :=
  .split 0 false
  (.split 1 true
  (.split 0 true
  (.split 2 false
  (.split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2159936497748393038454270930667897109952659465981422263768545293217033085878586109104776458587104225464932643619994683661160907916386058197366746417475590479900627313613545111880761890749882213547852114756012994148198907842944065479517601142227200 (-10439322076704640769101/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1205155310364241269666632987592588044362910452410650400240378874335984221660330710791755463634876060944266855793057681737812608816643622687870601659374225565957625394599038426517267699147853856273364497800084228565099902921840861540186004388528386 (-208840308478131515997563/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1067238032921192566768845817416632407911270135703728590152982934166947913001729263590831782661811307349493175889758148984731348733334032078024710410079238290049862513060462592139841544540474515185783274140153672946980050884000759322927426484879618 (-418641377576154563934417/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 77261867201456726154061255671220114623875068437193570393930091567048626752615572653972618744868644284210233700331917777427085236798997300592851015687275468013744222362254695827818824043032612642442938956616502913085797013562982257160812218704129 (-207743052210978385130431/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 51301854433029996305893903739906789718070369399730811383687368864048427064870615887127487135681042076372493364181365290931741147080855424137335853912925478622205011400548618085582389290252777783504766264663562886982213712198508614347176328642817 (-207950557840303199250943/54250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 300891026370518123136647101385133964200838970656624843697027332738541459477570437565567656392732150195860086210811339516882330194549725597549018631179511323195275590676631060302366904619713178360828019096818357369484684560039904377690397876666498 (-419598439600393910032803/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 410420899369189552544037544659693154014051753280316314412634951205497901327517683497659108478892420902689268126212350248585671918746171226797522333229453551499524658676529363699210806841705146619640976935037363688641260172463664647037776269615367 (-83837466879687203122429/21700000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2220478578510137633806986240121645087533876245438713908524471308092665558161063164166449374382095976143797832705269298771494016726024622984996606736820951520702433433481802518869182601930541442237672353413565045472572359771221555373829015537889544 (-412498884624783820302867/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3275348616051668914040671262662835972778982482195255801599477382460045311244666751118701112514107600632481274783031149932235313466875832348303226447526414329080095663041517182875424359896150805321585103724229393676461854246146836123556204780834947 (-41314081214422636068159/10850000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1400932329528751029330405338509700696639744211228880749100937265607054087029665630756659088556287641227170275121890345830123883652273841619030961631204970821147723808609150490811862379802569836906650361108018700817117471188966133683370832572006666 (-412547070847603955617549/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 791521418540376189413075147654972656313121562502668966542439551254176589709044766134057156177929183999239799872791453061818210180925247650584920105998664737815236742109369210348072243649398802339835629436830455963103110048565846457227498686075146 (-14903825922739184875931/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2590981512946036539991555278698658169526553516139194229122190891682710627931296493661616461353048702527970213473544561083943919046213620675483440990424187803656194423172880888356529072404332873199407897704572465508535097137474968502564822884630796 (-82983279818100556129801/21700000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1511510747796992427254146710448201882919511490533276937184032455822982835619399714388966387220697556285019946963037016008609617740380847486049371862711564164258968277968719236526758516905777095397710491878023488748056558629369490926308732760023304 (-14793908851164137960583/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900493172591019911154902202205413435984773001158142984354995604225335147192238667004751107304710241729527146348824222884680877379638339764598883465114933780758671825287593863872280369199261845891166414666199172844684074801069483627786552558706819 (-206736428294449432480167/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1467899198478163447513263373825785660486370396766949060052569809846885052566906939890895051480608824876159602379816727337107512410083411968018937263508782253660562162171291228801174702648654870003481783030015139485946340520040699409331063849337102 (-208926206234851835418399/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1495597062508159884646651560496776897872250893463258622636378322868689568270538045182428919998029857520647686989956102749654289573240740527694134580301448930179761391801500667696372026991627106556567246748105602179423179204978447622317736359969039 (-338385296014872940427/87500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 903505355272729796933525797338408208878521420440213245305217864721711242152709514318606851205240711765153767131169038808006108606971590085209668916586006706118536996474597535945384540737585088873384146978999673129612849742472724295551114558128400 (-104673831308275344875933/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2455770068875373863017686347650660308469355703509090032938895702646305427265943002342857794928398709639370827882591107805214270794281352905011279010161983845630948056442825895664908876447085131616566760411679252167669543924618676604948162601836675 (-414424072700687286220983/108500000000000000000000:ℚ) true))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1895550689221167932774609784868760279436296649847682173390334901851679813322016433486377331928513311593628998166246937982622283077727212965966545026930409196604176586346182939055065154891422518708150468031312161593696443147321776744620530284327178 (-208335324744742571939961/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3284959256510096657232935318240767285070151466331074176173904109238163356092547774161887733812423947781988651075874208168902936623631789123585255545631326307785327849899219398428100435593000961320095025226968249149746032032386905840054645181280384 (-102627661134381041158489/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1377836697804010666385504255853683063607157549765867357326300763495130823200743829797202290817720594675527866527128379846270628329420813015236242663945772319488292892849585993848232986513079543186506987517443967077730764110717108387534581117829387 (-104215847538035605519897/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2804594871639079091546798888535716424437626968026643951035547282004379258269948341666650210611512887456202276709666919511085165558008850452060760805186415611018224255480244803758628455841122423766649033361221349204207550954753521383442956082999427 (-417088691599132426395399/108500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2547339019872729865681111050828053511564149262330788983306549368475968118466867114032151805914187653384320785964338282853803519212331874157636622728848697367232638120683845218739839890355797466049358176278590830971572575615599609778240720149160067 (-25559105731118316216289/6781250000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3030993991725579648479891813676953783066226298747778623481207886521419824000057876314184371278907738692312003667585440152953835380566406960541699042247324030173455828941008604794418752185121928534026295885961223464963015132081102631408821736263810 (-3302794023541165156317/868000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1326049772086500698597120738785274272771272547909042647263474376546659572726535218899637761322484109481624894398750199389503496724399856168536692491457095316330348753014222171288184551635179188310553611834635604621296509604126984560783232764035349 (-209470733469036672384217/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2999746061183359234283601849950546849100674605225589918584909184107384845139425570923792340770153814861534079086801150689103221557716767751700996893071474932946854790786802628620875025924631231067679934610977961953574618316055647037934324541026433 (-416162500033538820608863/108500000000000000000000:ℚ) true))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3263992805143955501529972751643056929995949084496047806130772608195652546081690683164201779706183018735005171093151073538592825337060394369672481602887619090617868306883807002346176113189573218176407460121750124708990601937153901606696676643778690 (-205525938943869506415013/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3067227409121358975542686076308597075885916917442574722782953857022713750655768434063015933720736956027565151410010905589444116284043398016477052213714827768491746371664395665576867247779808250686433096595260909654985670559028001389453474907984148 (-59665846579886325263891/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3309589052493027253297562136150577122012181630293263086004266631463136834309182244326385677873326308144998957774222570183541413983919407560452293400866688282417690225209108202997441107389334601640593319046337113259962456930789703523051003077021826 (-413588556743116243730277/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1529205965051316649518400987202193697206134514853424395330798055844423753431690589873919452162455681369371650054964440352590278808335645508172371317801152074382537923887404086963134945601020604972144626341273052831491875472389408227227970077802771 (-104730392966845061474147/27125000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1754602981546894339382766833952547839494247182732561032761848716798765749521096834424369917469426581042992415516805850711634509334997664604384594505794614608079843222758782634734134032328131882285247117249532082565029139700780362289280335418310932 (-415773523747303992741687/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1521733855799852754472133650231110053461195829933961773923242439263185696715083497974160183211338052581527434318048815553646931609358553640168440217160414968803968876527943885126366702204999903769619182345916781816706353476468027493168501032726804 (-419458328688933938142001/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2560150307258939475628989596593069796368512593919669476673980602832856817266711737275623740669566218547227421987281488046912548354230451060012601913393851592735169858671698838402645480822891719774900995654871769100854424222335154996957501490282776 (-104546151547144544575021/27125000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1749538624585122349595918641221240843293851549888275620952700906605061060923757175937354787353277238847409557545871489793959341765578092331191990049966230789472181518703906317811298658848226603707910186955411337395635365702125649961099447891214612 (-59222567218873229598189/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383535766389612611954852755854725495056616717969601592218301341829492939477706357500239711701205442175871617799868666259567289521696785969405417176865338609252461668621104972996143104915792797696449831780617691556187530338266285482329873280483604 (-41837093908712002932769/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2572439119248629124743084353052574636381043013638090737443666946807670429007395951378662662282583888499329163065136263619342100843239253715472113639270779821657396289979998033265517965107999697775163134685203589748845669735711921394596451811934488 (-59431216066462904346471/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1006777426960799887491997712213944194751733768405097009554378427090278203177958662545280651243583211544067429198822388727865624947151294607373315458271449942846908263454670376303587968058822567926878558586769620709211448525824719041349366101393683 (-299077658684966417651/77500000000000000000:ℚ) true)))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (63/20:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤174) (j : Fin n) :
    Fin 174 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough174 : ∀ j : Fin 46,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N128 (16/11:ℚ) := by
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
  by_cases h174 : j.val<174
  · let offset : Fin 46 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough174 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 174 25 4 :=
  .split 2 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2159936497748393038454270930667897109952659465981422263768545293217033085878586109104776458587104225464932643619994683661160907916386058197366746417475590479900627313613545111880761890749882213547852114756012994148198907842944065479517601142227200 (-10439322076704640769101/2712500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1205155310364241269666632987592588044362910452410650400240378874335984221660330710791755463634876060944266855793057681737812608816643622687870601659374225565957625394599038426517267699147853856273364497800084228565099902921840861540186004388528386 (-208840308478131515997563/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1067238032921192566768845817416632407911270135703728590152982934166947913001729263590831782661811307349493175889758148984731348733334032078024710410079238290049862513060462592139841544540474515185783274140153672946980050884000759322927426484879618 (-418641377576154563934417/108500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 77261867201456726154061255671220114623875068437193570393930091567048626752615572653972618744868644284210233700331917777427085236798997300592851015687275468013744222362254695827818824043032612642442938956616502913085797013562982257160812218704129 (-207743052210978385130431/54250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 51301854433029996305893903739906789718070369399730811383687368864048427064870615887127487135681042076372493364181365290931741147080855424137335853912925478622205011400548618085582389290252777783504766264663562886982213712198508614347176328642817 (-207950557840303199250943/54250000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 174 25 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 300891026370518123136647101385133964200838970656624843697027332738541459477570437565567656392732150195860086210811339516882330194549725597549018631179511323195275590676631060302366904619713178360828019096818357369484684560039904377690397876666498 (-419598439600393910032803/108500000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 174 25 4 :=
  .split 0 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 410420899369189552544037544659693154014051753280316314412634951205497901327517683497659108478892420902689268126212350248585671918746171226797522333229453551499524658676529363699210806841705146619640976935037363688641260172463664647037776269615367 (-83837466879687203122429/21700000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 174 25 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 174 25 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2220478578510137633806986240121645087533876245438713908524471308092665558161063164166449374382095976143797832705269298771494016726024622984996606736820951520702433433481802518869182601930541442237672353413565045472572359771221555373829015537889544 (-412498884624783820302867/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3275348616051668914040671262662835972778982482195255801599477382460045311244666751118701112514107600632481274783031149932235313466875832348303226447526414329080095663041517182875424359896150805321585103724229393676461854246146836123556204780834947 (-41314081214422636068159/10850000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 174 25 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1400932329528751029330405338509700696639744211228880749100937265607054087029665630756659088556287641227170275121890345830123883652273841619030961631204970821147723808609150490811862379802569836906650361108018700817117471188966133683370832572006666 (-412547070847603955617549/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 791521418540376189413075147654972656313121562502668966542439551254176589709044766134057156177929183999239799872791453061818210180925247650584920105998664737815236742109369210348072243649398802339835629436830455963103110048565846457227498686075146 (-14903825922739184875931/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2590981512946036539991555278698658169526553516139194229122190891682710627931296493661616461353048702527970213473544561083943919046213620675483440990424187803656194423172880888356529072404332873199407897704572465508535097137474968502564822884630796 (-82983279818100556129801/21700000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 174 25 4 :=
  .split 0 true packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 174 25 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1511510747796992427254146710448201882919511490533276937184032455822982835619399714388966387220697556285019946963037016008609617740380847486049371862711564164258968277968719236526758516905777095397710491878023488748056558629369490926308732760023304 (-14793908851164137960583/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1900493172591019911154902202205413435984773001158142984354995604225335147192238667004751107304710241729527146348824222884680877379638339764598883465114933780758671825287593863872280369199261845891166414666199172844684074801069483627786552558706819 (-206736428294449432480167/54250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1467899198478163447513263373825785660486370396766949060052569809846885052566906939890895051480608824876159602379816727337107512410083411968018937263508782253660562162171291228801174702648654870003481783030015139485946340520040699409331063849337102 (-208926206234851835418399/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1495597062508159884646651560496776897872250893463258622636378322868689568270538045182428919998029857520647686989956102749654289573240740527694134580301448930179761391801500667696372026991627106556567246748105602179423179204978447622317736359969039 (-338385296014872940427/87500000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 174 25 4 :=
  .split 2 false packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 903505355272729796933525797338408208878521420440213245305217864721711242152709514318606851205240711765153767131169038808006108606971590085209668916586006706118536996474597535945384540737585088873384146978999673129612849742472724295551114558128400 (-104673831308275344875933/27125000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 174 25 4 :=
  .split 1 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 2455770068875373863017686347650660308469355703509090032938895702646305427265943002342857794928398709639370827882591107805214270794281352905011279010161983845630948056442825895664908876447085131616566760411679252167669543924618676604948162601836675 (-414424072700687286220983/108500000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 174 25 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1895550689221167932774609784868760279436296649847682173390334901851679813322016433486377331928513311593628998166246937982622283077727212965966545026930409196604176586346182939055065154891422518708150468031312161593696443147321776744620530284327178 (-208335324744742571939961/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3284959256510096657232935318240767285070151466331074176173904109238163356092547774161887733812423947781988651075874208168902936623631789123585255545631326307785327849899219398428100435593000961320095025226968249149746032032386905840054645181280384 (-102627661134381041158489/27125000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1377836697804010666385504255853683063607157549765867357326300763495130823200743829797202290817720594675527866527128379846270628329420813015236242663945772319488292892849585993848232986513079543186506987517443967077730764110717108387534581117829387 (-104215847538035605519897/27125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2804594871639079091546798888535716424437626968026643951035547282004379258269948341666650210611512887456202276709666919511085165558008850452060760805186415611018224255480244803758628455841122423766649033361221349204207550954753521383442956082999427 (-417088691599132426395399/108500000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 174 25 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 2547339019872729865681111050828053511564149262330788983306549368475968118466867114032151805914187653384320785964338282853803519212331874157636622728848697367232638120683845218739839890355797466049358176278590830971572575615599609778240720149160067 (-25559105731118316216289/6781250000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 174 25 4 :=
  .split 1 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 174 25 4 :=
  .split 2 true packedTree13 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 174 25 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3030993991725579648479891813676953783066226298747778623481207886521419824000057876314184371278907738692312003667585440152953835380566406960541699042247324030173455828941008604794418752185121928534026295885961223464963015132081102631408821736263810 (-3302794023541165156317/868000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1326049772086500698597120738785274272771272547909042647263474376546659572726535218899637761322484109481624894398750199389503496724399856168536692491457095316330348753014222171288184551635179188310553611834635604621296509604126984560783232764035349 (-209470733469036672384217/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2999746061183359234283601849950546849100674605225589918584909184107384845139425570923792340770153814861534079086801150689103221557716767751700996893071474932946854790786802628620875025924631231067679934610977961953574618316055647037934324541026433 (-416162500033538820608863/108500000000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 174 25 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 3263992805143955501529972751643056929995949084496047806130772608195652546081690683164201779706183018735005171093151073538592825337060394369672481602887619090617868306883807002346176113189573218176407460121750124708990601937153901606696676643778690 (-205525938943869506415013/54250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3067227409121358975542686076308597075885916917442574722782953857022713750655768434063015933720736956027565151410010905589444116284043398016477052213714827768491746371664395665576867247779808250686433096595260909654985670559028001389453474907984148 (-59665846579886325263891/15500000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 174 25 4 :=
  .split 2 true packedTree20 packedTree21

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 3309589052493027253297562136150577122012181630293263086004266631463136834309182244326385677873326308144998957774222570183541413983919407560452293400866688282417690225209108202997441107389334601640593319046337113259962456930789703523051003077021826 (-413588556743116243730277/108500000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 174 25 4 :=
  .split 0 true packedTree22 packedTree23

private theorem packedTree24OK : packedTree24.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 1529205965051316649518400987202193697206134514853424395330798055844423753431690589873919452162455681369371650054964440352590278808335645508172371317801152074382537923887404086963134945601020604972144626341273052831491875472389408227227970077802771 (-104730392966845061474147/27125000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 174 25 4 :=
  .split 1 true packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 174 25 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1754602981546894339382766833952547839494247182732561032761848716798765749521096834424369917469426581042992415516805850711634509334997664604384594505794614608079843222758782634734134032328131882285247117249532082565029139700780362289280335418310932 (-415773523747303992741687/108500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1521733855799852754472133650231110053461195829933961773923242439263185696715083497974160183211338052581527434318048815553646931609358553640168440217160414968803968876527943885126366702204999903769619182345916781816706353476468027493168501032726804 (-419458328688933938142001/108500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2560150307258939475628989596593069796368512593919669476673980602832856817266711737275623740669566218547227421987281488046912548354230451060012601913393851592735169858671698838402645480822891719774900995654871769100854424222335154996957501490282776 (-104546151547144544575021/27125000000000000000000:ℚ) true))

private theorem packedTree27OK : packedTree27.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree28 : ClippedChartTree 174 25 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1749538624585122349595918641221240843293851549888275620952700906605061060923757175937354787353277238847409557545871489793959341765578092331191990049966230789472181518703906317811298658848226603707910186955411337395635365702125649961099447891214612 (-59222567218873229598189/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1383535766389612611954852755854725495056616717969601592218301341829492939477706357500239711701205442175871617799868666259567289521696785969405417176865338609252461668621104972996143104915792797696449831780617691556187530338266285482329873280483604 (-41837093908712002932769/10850000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2572439119248629124743084353052574636381043013638090737443666946807670429007395951378662662282583888499329163065136263619342100843239253715472113639270779821657396289979998033265517965107999697775163134685203589748845669735711921394596451811934488 (-59431216066462904346471/15500000000000000000000:ℚ) true))

private theorem packedTree28OK : packedTree28.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree29 : ClippedChartTree 174 25 4 :=
  .split 2 true packedTree27 packedTree28

private theorem packedTree29OK : packedTree29.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree27OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 174 25 4 :=
  .leaf (decodeClippedLeaf 16 1006777426960799887491997712213944194751733768405097009554378427090278203177958662545280651243583211544067429198822388727865624947151294607373315458271449942846908263454670376303587968058822567926878558586769620709211448525824719041349366101393683 (-299077658684966417651/77500000000000000000:ℚ) true)

private theorem packedTree30OK : packedTree30.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree31 : ClippedChartTree 174 25 4 :=
  .split 1 true packedTree29 packedTree30

private theorem packedTree31OK : packedTree31.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree29OK,packedTree30OK⟩

private def packedTree32 : ClippedChartTree 174 25 4 :=
  .split 2 false packedTree26 packedTree31

private theorem packedTree32OK : packedTree32.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree26OK,packedTree31OK⟩

private def packedTree33 : ClippedChartTree 174 25 4 :=
  .split 0 true packedTree19 packedTree32

private theorem packedTree33OK : packedTree33.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree32OK⟩

private def packedTree34 : ClippedChartTree 174 25 4 :=
  .split 0 false packedTree6 packedTree33

private theorem packedTree34OK : packedTree34.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree33OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  rw [show tree=packedTree34 from rfl]
  exact packedTree34OK

private theorem numeric310Collision200S1CompactSplitPartTeGrouped4Support16 (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(63/20 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (63/20:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (63/20 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(74512619/65100000:ℚ),(256391473/108500000:ℚ),(877/1250:ℚ),(246134953621/1000000000000:ℚ),(42795567639/250000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,false,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,true],![true,false,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,false,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision200S1CompactSplitPartTeGrouped4Support16

#print axioms solution
