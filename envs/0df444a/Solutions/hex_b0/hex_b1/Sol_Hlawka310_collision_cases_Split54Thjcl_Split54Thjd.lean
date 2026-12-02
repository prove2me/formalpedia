-- Prove2me | solution 1 for Hlawka310.collision_cases_Split54Thjcl_Split54Thjd
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T21:06:53.17718+00:00
-- url     : https://prove2.me/submissions/d0396299-c6b3-4e8f-9f53-de2b82d44b00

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

private def supportWords_packet0 : Array ℕ := #[645059438823724955104477541344906069974446195343036374446466751524025348533246975794632101331856969683118335710206524965383569412068348690772346554163897944380573841110156924270812956385433665708560189502292845252429951868858822005702130380208871515747947810780759466220243700469028113852683464390305527064905627535444633577456287522507283558611741436048045005644886591825832506975208855835884525543925932129275605,
  141956630207955769011707104339281555461807418165739608871744116791045061574247025595314693127634354258667672952559105870109111019781455006886831538394712961372129143027523657276909437876602834417533780453324729734323243294928320683295802068488305643807184030510521204073509574554680294666090897611349938971152290734151143733296941186965802830512533126911966286061946384019471546391171474297304365635495210020985395,
  718178818805554472845794464543962210178991177332208448224667082748228660327148864742363693292260420531923435861203287464760347247674370978864863773632231561262933340954345905438649015022952357877353031663332243240315993402879872571221928331049112727644262662985558264727406054053803041477374910185089500231146953933420429656266700696261511183535120572195225111204511751528292690573550549466423472150251108613704711,
  370123414491289451441880963942653346273912499021789249528612388377716495731109598251600136540206264617139274320189116021270655152994634624747080308837621449791764756767753628703484456112431133898505850102890148846271120820471861531042905607207116087872051719416060491217121601467734352287099190002012880310055856276983156094764337217554147043133309390452770637649827725197515717927890273534914380600982830790440108,
  452498882978141982460184900323223752405224334395693961316349602353931408346639133506082472673344174694823964012368279203870498847448944686734092807468082322454121878089390264255318669405884925910149937267552652852610846341227941928829132197438588666527428893888028827303741675602878838126645664560162457407071062299412306581237663032509964419494537291600901131306522612188880747690686615135134356012727267339040227,
  104552210019290559912677469482062991596896987627068300804234509652214391726897090742646552089756353337483574578167570617353377360281134691995864596116777588926829859260933816106300021536194101181753265407277641333304923681967318899797834352413893332460221956258636860227213826949811085051279056979771619184251384113601578971862384748767956846625096354357977686621429584515780252114885716853397499937823955975739051,
  472618587197326517187345737077172422173279749715903158798351444214003142705408321158510060019904958213983241590613080588907663378977071651564370525795601924519439456262935590851554301329969425462791612099966286908167571560828745074944658021616602466921900161465068820001495172682301707184516941835242201387585994425473232216815979982797970329305509400203148086739989164881696954258048028470474770342504769843294371,
  474017398029665061636962648392667091974528321682537110490847936575111536626248305640810355875366587224764579038078157385351651251741375087214792265949857194896218164699120563275586744546680138010009933189364441734366509169846681557360723437974446668971141612910758997361026715969924815671676377655009591898772060800603317117086995340568688579088115228969704100095235166384709721906307089510362237286636133442654292,
  488503410725954559517153143023453704352299368257284085297247620535493225124886684341785622005776052857419275808514684317313740723966182657565011052189982444650481903514762875191929962331133254390340748196707406645423486435865444356488924703023533642544417811286510161967514065793601659932271737857050039963501324710097920571145308853298793387128984538168103261748077739437086678256031125497882887855178095123988153,
  436355806646921804097980385997375414673823606147220440119725662886142360443568840833935727331090234292312462063836140047886809090008519832147888253127031162060551410035501639770321905182938186192510924526365987370557479188188806389232857711897238711596817546592220017309882168153140971350865680829056872869356653738336689540389949058666046108500605250605850766566827171451249531484424649181828513915121944804810343,
  666149739888015983498285065968777512053240884684169485868202863059523487637565443318943642815342748086893610602092669945367868251229900934529047649180273086804528734790568409583710809745272396348006509941627698808854344579617743087377549107346969601181060323]

private def model_packet0 : ClippedChartReplay 64 170 34 3 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet0[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(12130545853503/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(666193749561/1000000000000:ℚ),(577166326259/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(7/8:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1801924073631/2500000000000:ℚ),(516526459713/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(7/8:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(742850912067/1250000000000:ℚ),(697224887997/1250000000000:ℚ),(607896933567/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1322071551213/2000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(1322071551213/2000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet0 : ClippedChartTree 170 34 3 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 343928475274834941554716682668406212333692889302687361711364524020856928987149709344579821921027809218917534782355016654303967483419485033250937862407209651596993550146546236479014952124617799524878299790578621797832288505554212266796317062062336 (-93845488836578208363/25000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1887831941576481343563798795312140726617853683677316668596422024856765557168980630134000507645171723791700645567641475823974971549106049857195467116325993198564270618768830951523411092026713453776910439476936059091583170830669525892617962203808003 (-937811184401824600641/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1667024680906028794757038230420221837936893741729022173863211719584483237170114364629255458794930556792311366085059785837955073919564999277457467632219640513664485054972863878793165486368010915417431097624105418990617240582016080928552634460045574 (-234678286140939413739/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1828164047925660315719659650294631456664984532700871575096679088377118974373532615092240339022434021647285418854392033580548055315452793598507161091972244800920904048974948410168719596929535261251741934139642257023263455333857496294433788260155655 (-469378957770251727/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 985212885956346404088177182290829537968218104865268372454676715248632366362765732247586330555416765938087344011174425133695142359122573867555285449510331040526964185507824170746414570889656949455574118140582820906676960909507168291996499212058888 (-114811854323001623163/31250000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2712007303296306410509569025147144390204421225282702142551572460056758128698905810466619225459380568915132034096400537495329586660489824813054576590341654804118093360496379152607345990865915925603439530348995928557192448293634012804063036716454017 (-116728277287700177583/31250000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2251950095911310254100720161315116939397399040899458828383214140585742803621485029526711787053672335724752439041506740674392327374783802968884932885025882117953453875817263702917330530348259057258358130368245859416761807394652470267304165932744835 (-234797851222845275589/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2503556394308607656514322195356250052961657284672078243293586243629998710425667457850800912612334993513852826327144694484431291242574965690132268823445934644461334110405914796290913532437257887103586943530890392531896601730208548619261839081898247 (-470641783252491466857/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1268203496628561537137730072183731344558852210327479829311451895453128622780729375178735217669636189383536851550410259230378140305858203287691243687882622332163884788730244940320258482794612137120765038953418427552237287447656925918266944672137480 (-459802762663294361121/125000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1427876786068626258280465077674456513041213066649212215449706826965842487479752430272743097857360005423394624425350670646951876226452181026139700212832433921451537422046586485393598024052890707658893969828413108411152493023040888103468768111264000 (-938158313000025477/250000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2617216841779133918571181729417566102802583852628736892404764821096160668423462448843884854413286411033174444583825766816263516549039250594351665905943512118686079120046879753281690924761161484723507194125628280259579071639221831191088046895566977 (-933905919545802843/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2720505088611589652414355541326558418585832635416367200901571676612901849717441202748532731660408324023493657542866762642963613281794405867885873886359646764207496961511946853433012065061306402573230723314825408938832368540344851013214557121184016 (-37638525101228865417/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1871260180566372901253789295626326270913158030204737045721106047479424121318938120226806983960693084711138364975937504495636010212666152062796979268740942440197233955387065632675350665750395149532686155184820724559746071388814627899892533659861248 (-462320256659641521/125000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1342691859811331069221686539932265805077054724464865774897169300863655542857994016954995045375196955286918974922810542461456513533016768906977928982179865716870537822563478514101504482388234105111805361610399822960024919860183313085694897052090641 (-464580790485862964049/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 649522456715669504056289928359705963194889890515322159699900078778950527431287579373173692093438128978619922216374595504274092832677877046276659359230972960250486861047071914008256057323606476990511946579204022195705737792885887587997089181843730 (-470202722929395075429/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 807724980128519378052479624096920297549200941199625516878346923322632802070091398741251682362347935140393914208766815621041111861283606360182146525029377887022585622458597025417815147575523222743098232061514955384428108005005495472745071969235075 (-114642552787397411121/31250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 801897864828261021449669622504593104411355230607802850947653166405339011915393920831258107683801440733064918672612718816173627697295036419494516702560593253705812634749705191973753892625921266344175951325459903347601507074866013859270659160256787 (-470613495133221676329/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 144031274364089580841054029340057865028817119469213913173799341011167528459304695053415452594250342207689058752944996108123337912921870033638049059525297341102929253165363009939383424800463212388063554617636047590923621238160695471557903851815043 (-928435039948879801449/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1159333105885461846810062572222352341288542732489288556962645497826046216109934156636020513743722490888756202671983248882350199916103405401990911533150264232323260515037442047412455607584507705517641810437025307489880026750965249464284225469677696 (-1822456938919773261/500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1608314611062786692645645568261653974474718671212373643714850627313090786068030837571135230541310334034645764700356443800474544690125735041996131141186905851714554492103209250894543371151747368224451033967106891329596220770463600439589700676518166 (-235266497305835122401/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1109796687132910580066636797436917793655502756818492399892066188350909204281259746831487711878184554261487975670840879037289022660964172683793478054041362559203204751245246848143601786911726963089723300069631968019273102277505067284703243916747031 (-938937313030119278097/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112505374318366825681113759559712188351864543836292246941300143164089419826048289915710023786273890194820532105814555397383734531012427870498358345485579116088415034875006591501434001009267043190935243578461801647301465790056679593387108362780954 (-938631195642797840253/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1380389896158519345556310725207754661002222214925982676032457669903916598697911386370483666769310917374538135187788619839910242138683100124907625463914911922108227377790585227248436872025391088996654250295554413060329814904789415445844206133358723 (-1845970706137674879/500000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 369651747483963277073705503002685555091173223453894073994238032292915842411439803289437225732193695409298555861128039118676965730777474345106476780256196373472151970897317356671750180041840378760114284398739417208463764972418768870976967100252445 (-939270533077000080099/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 483533672012000835247875658755638134524652766596365750898702862543243876602385062785429111723812448242666284447794238853654534838592408166111716094558289591590614306979688203348833128819758677144743254468173054922786659250705997344734916589089054 (-1881156684848326560033/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 965906431573884128021091141737072200437303016712657420371888227900247222051266396352043456164418540594793856678320810253580071741481430472507464369809287818862930129598055306550058155388526064942107946655846689898845284624019202403056140834361473 (-92424428101166513997/25000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 945625066596858350015518551001906103119416186371218094100803726738444927609091251780597214570666407787207889934030031520599169029507194559301716514546076285482528443995004746954021567901099474604658774270178284734099482857666580450543626981634179 (-182895426012273687921/50000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1611251063965597861119245083774434225381751481730471939265191864361036670699236858331417142540419400495235285509950839116550324012027629009468603416839580866190435680214699274947991398973202472693826497717340935220860911085179706256910764413174049 (-940843607805905632863/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 438266866251003627323143548341614774477922906126771144141819671748509764832508101781533587631552523384962039671020068070325386856417145933763173277080124889764464053322926291623047917387987456466229296695846192682510511436379458814654611336388737 (-1879171219564295701623/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1143170255651062378911551544702164515185370801109607704698541990682182313692368890499807220357441500228099342907747852030943183102692561247702269992373891789143831809592339874569527933706904410007925056303169464016247468400212046114314140848484483 (-1838499947963947268589/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 629403338074200005067089555085075349026165044273134438322763996823379844224196615778574182683263673181894789369816405753503479909261033342553200139049960785658840715202967570626940032673080322265090008236196536304154077030026167276661595773571200 (-455104234714553074203/125000000000000000000:ℚ) true)))))

private theorem cap_checked_packet0 : ∀ j,ClippedCapPowers.Valid (model_packet0.capPower j) (model_packet0.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet0 {n : ℕ} (start : ℕ) (bound : start+n≤170) (j : Fin n) :
    Fin 170 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet0 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model_packet0.core.support (supportIndex_packet0 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough170 : ∀ j : Fin 42,((model_packet0.core.support (supportIndex_packet0 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet0 : ∀ j,((model_packet0.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h170 : j.val<170
  · let offset : Fin 42 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex_packet0 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough170 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet0 : ClippedChartTree 170 34 3 :=
  .leaf (decodeClippedLeaf 16 343928475274834941554716682668406212333692889302687361711364524020856928987149709344579821921027809218917534782355016654303967483419485033250937862407209651596993550146546236479014952124617799524878299790578621797832288505554212266796317062062336 (-93845488836578208363/25000000000000000000:ℚ) true)

private theorem packedTree0OK_packet0 : packedTree0_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet0 : ClippedChartTree 170 34 3 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1887831941576481343563798795312140726617853683677316668596422024856765557168980630134000507645171723791700645567641475823974971549106049857195467116325993198564270618768830951523411092026713453776910439476936059091583170830669525892617962203808003 (-937811184401824600641/250000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1667024680906028794757038230420221837936893741729022173863211719584483237170114364629255458794930556792311366085059785837955073919564999277457467632219640513664485054972863878793165486368010915417431097624105418990617240582016080928552634460045574 (-234678286140939413739/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1828164047925660315719659650294631456664984532700871575096679088377118974373532615092240339022434021647285418854392033580548055315452793598507161091972244800920904048974948410168719596929535261251741934139642257023263455333857496294433788260155655 (-469378957770251727/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 985212885956346404088177182290829537968218104865268372454676715248632366362765732247586330555416765938087344011174425133695142359122573867555285449510331040526964185507824170746414570889656949455574118140582820906676960909507168291996499212058888 (-114811854323001623163/31250000000000000000:ℚ) true)))

private theorem packedTree1OK_packet0 : packedTree1_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2_packet0 : ClippedChartTree 170 34 3 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 2712007303296306410509569025147144390204421225282702142551572460056758128698905810466619225459380568915132034096400537495329586660489824813054576590341654804118093360496379152607345990865915925603439530348995928557192448293634012804063036716454017 (-116728277287700177583/31250000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2251950095911310254100720161315116939397399040899458828383214140585742803621485029526711787053672335724752439041506740674392327374783802968884932885025882117953453875817263702917330530348259057258358130368245859416761807394652470267304165932744835 (-234797851222845275589/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2503556394308607656514322195356250052961657284672078243293586243629998710425667457850800912612334993513852826327144694484431291242574965690132268823445934644461334110405914796290913532437257887103586943530890392531896601730208548619261839081898247 (-470641783252491466857/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1268203496628561537137730072183731344558852210327479829311451895453128622780729375178735217669636189383536851550410259230378140305858203287691243687882622332163884788730244940320258482794612137120765038953418427552237287447656925918266944672137480 (-459802762663294361121/125000000000000000000:ℚ) true)))

private theorem packedTree2OK_packet0 : packedTree2_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree3_packet0 : ClippedChartTree 170 34 3 :=
  .split 1 false packedTree1_packet0 packedTree2_packet0

private theorem packedTree3OK_packet0 : packedTree3_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet0,packedTree2OK_packet0⟩

private def packedTree4_packet0 : ClippedChartTree 170 34 3 :=
  .leaf (decodeClippedLeaf 16 1427876786068626258280465077674456513041213066649212215449706826965842487479752430272743097857360005423394624425350670646951876226452181026139700212832433921451537422046586485393598024052890707658893969828413108411152493023040888103468768111264000 (-938158313000025477/250000000000000000:ℚ) true)

private theorem packedTree4OK_packet0 : packedTree4_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree5_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 false packedTree3_packet0 packedTree4_packet0

private theorem packedTree5OK_packet0 : packedTree5_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet0,packedTree4OK_packet0⟩

private def packedTree6_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2617216841779133918571181729417566102802583852628736892404764821096160668423462448843884854413286411033174444583825766816263516549039250594351665905943512118686079120046879753281690924761161484723507194125628280259579071639221831191088046895566977 (-933905919545802843/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2720505088611589652414355541326558418585832635416367200901571676612901849717441202748532731660408324023493657542866762642963613281794405867885873886359646764207496961511946853433012065061306402573230723314825408938832368540344851013214557121184016 (-37638525101228865417/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1871260180566372901253789295626326270913158030204737045721106047479424121318938120226806983960693084711138364975937504495636010212666152062796979268740942440197233955387065632675350665750395149532686155184820724559746071388814627899892533659861248 (-462320256659641521/125000000000000000:ℚ) true))

private theorem packedTree6OK_packet0 : packedTree6_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7_packet0 : ClippedChartTree 170 34 3 :=
  .split 1 true packedTree5_packet0 packedTree6_packet0

private theorem packedTree7OK_packet0 : packedTree7_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK_packet0,packedTree6OK_packet0⟩

private def packedTree8_packet0 : ClippedChartTree 170 34 3 :=
  .split 1 false packedTree0_packet0 packedTree7_packet0

private theorem packedTree8OK_packet0 : packedTree8_packet0.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet0,packedTree7OK_packet0⟩

private def packedTree9_packet0 : ClippedChartTree 170 34 3 :=
  .leaf (decodeClippedLeaf 16 1342691859811331069221686539932265805077054724464865774897169300863655542857994016954995045375196955286918974922810542461456513533016768906977928982179865716870537822563478514101504482388234105111805361610399822960024919860183313085694897052090641 (-464580790485862964049/125000000000000000000:ℚ) true)

private theorem packedTree9OK_packet0 : packedTree9_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet0 : ClippedChartTree 170 34 3 :=
  .split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 649522456715669504056289928359705963194889890515322159699900078778950527431287579373173692093438128978619922216374595504274092832677877046276659359230972960250486861047071914008256057323606476990511946579204022195705737792885887587997089181843730 (-470202722929395075429/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 807724980128519378052479624096920297549200941199625516878346923322632802070091398741251682362347935140393914208766815621041111861283606360182146525029377887022585622458597025417815147575523222743098232061514955384428108005005495472745071969235075 (-114642552787397411121/31250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 801897864828261021449669622504593104411355230607802850947653166405339011915393920831258107683801440733064918672612718816173627697295036419494516702560593253705812634749705191973753892625921266344175951325459903347601507074866013859270659160256787 (-470613495133221676329/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 144031274364089580841054029340057865028817119469213913173799341011167528459304695053415452594250342207689058752944996108123337912921870033638049059525297341102929253165363009939383424800463212388063554617636047590923621238160695471557903851815043 (-928435039948879801449/250000000000000000000:ℚ) true)))

private theorem packedTree10OK_packet0 : packedTree10_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree11_packet0 : ClippedChartTree 170 34 3 :=
  .leaf (decodeClippedLeaf 16 1159333105885461846810062572222352341288542732489288556962645497826046216109934156636020513743722490888756202671983248882350199916103405401990911533150264232323260515037442047412455607584507705517641810437025307489880026750965249464284225469677696 (-1822456938919773261/500000000000000000:ℚ) true)

private theorem packedTree11OK_packet0 : packedTree11_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 true packedTree10_packet0 packedTree11_packet0

private theorem packedTree12OK_packet0 : packedTree12_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet0,packedTree11OK_packet0⟩

private def packedTree13_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1608314611062786692645645568261653974474718671212373643714850627313090786068030837571135230541310334034645764700356443800474544690125735041996131141186905851714554492103209250894543371151747368224451033967106891329596220770463600439589700676518166 (-235266497305835122401/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1109796687132910580066636797436917793655502756818492399892066188350909204281259746831487711878184554261487975670840879037289022660964172683793478054041362559203204751245246848143601786911726963089723300069631968019273102277505067284703243916747031 (-938937313030119278097/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2112505374318366825681113759559712188351864543836292246941300143164089419826048289915710023786273890194820532105814555397383734531012427870498358345485579116088415034875006591501434001009267043190935243578461801647301465790056679593387108362780954 (-938631195642797840253/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1380389896158519345556310725207754661002222214925982676032457669903916598697911386370483666769310917374538135187788619839910242138683100124907625463914911922108227377790585227248436872025391088996654250295554413060329814904789415445844206133358723 (-1845970706137674879/500000000000000000:ℚ) true))

private theorem packedTree13OK_packet0 : packedTree13_packet0.check model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree14_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 369651747483963277073705503002685555091173223453894073994238032292915842411439803289437225732193695409298555861128039118676965730777474345106476780256196373472151970897317356671750180041840378760114284398739417208463764972418768870976967100252445 (-939270533077000080099/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 483533672012000835247875658755638134524652766596365750898702862543243876602385062785429111723812448242666284447794238853654534838592408166111716094558289591590614306979688203348833128819758677144743254468173054922786659250705997344734916589089054 (-1881156684848326560033/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 965906431573884128021091141737072200437303016712657420371888227900247222051266396352043456164418540594793856678320810253580071741481430472507464369809287818862930129598055306550058155388526064942107946655846689898845284624019202403056140834361473 (-92424428101166513997/25000000000000000000:ℚ) true))

private theorem packedTree14OK_packet0 : packedTree14_packet0.check model_packet0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false true).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree15_packet0 : ClippedChartTree 170 34 3 :=
  .split 0 false packedTree13_packet0 packedTree14_packet0

private theorem packedTree15OK_packet0 : packedTree15_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet0,packedTree14OK_packet0⟩

private def packedTree16_packet0 : ClippedChartTree 170 34 3 :=
  .leaf (decodeClippedLeaf 16 945625066596858350015518551001906103119416186371218094100803726738444927609091251780597214570666407787207889934030031520599169029507194559301716514546076285482528443995004746954021567901099474604658774270178284734099482857666580450543626981634179 (-182895426012273687921/50000000000000000000:ℚ) true)

private theorem packedTree16OK_packet0 : packedTree16_packet0.check model_packet0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 true packedTree15_packet0 packedTree16_packet0

private theorem packedTree17OK_packet0 : packedTree17_packet0.check model_packet0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet0,packedTree16OK_packet0⟩

private def packedTree18_packet0 : ClippedChartTree 170 34 3 :=
  .split 1 false packedTree12_packet0 packedTree17_packet0

private theorem packedTree18OK_packet0 : packedTree18_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK_packet0,packedTree17OK_packet0⟩

private def packedTree19_packet0 : ClippedChartTree 170 34 3 :=
  .split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1611251063965597861119245083774434225381751481730471939265191864361036670699236858331417142540419400495235285509950839116550324012027629009468603416839580866190435680214699274947991398973202472693826497717340935220860911085179706256910764413174049 (-940843607805905632863/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 438266866251003627323143548341614774477922906126771144141819671748509764832508101781533587631552523384962039671020068070325386856417145933763173277080124889764464053322926291623047917387987456466229296695846192682510511436379458814654611336388737 (-1879171219564295701623/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1143170255651062378911551544702164515185370801109607704698541990682182313692368890499807220357441500228099342907747852030943183102692561247702269992373891789143831809592339874569527933706904410007925056303169464016247468400212046114314140848484483 (-1838499947963947268589/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 629403338074200005067089555085075349026165044273134438322763996823379844224196615778574182683263673181894789369816405753503479909261033342553200139049960785658840715202967570626940032673080322265090008236196536304154077030026167276661595773571200 (-455104234714553074203/125000000000000000000:ℚ) true))

private theorem packedTree19OK_packet0 : packedTree19_packet0.check model_packet0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree20_packet0 : ClippedChartTree 170 34 3 :=
  .split 1 true packedTree18_packet0 packedTree19_packet0

private theorem packedTree20OK_packet0 : packedTree20_packet0.check model_packet0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree18OK_packet0,packedTree19OK_packet0⟩

private def packedTree21 : ClippedChartTree 170 34 3 :=
  .split 1 false packedTree9_packet0 packedTree20_packet0

private theorem packedTree21OK : packedTree21.check model_packet0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet0,packedTree20OK_packet0⟩

private def packedTree22 : ClippedChartTree 170 34 3 :=
  .split 0 false packedTree8_packet0 packedTree21

private theorem packedTree22OK : packedTree22.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet0,packedTree21OK⟩

private theorem tree_checked_packet0 : tree_packet0.check model_packet0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true)=true := by
  rw [show tree_packet0=packedTree22 from rfl]
  exact packedTree22OK

private theorem numeric310Collision54S0CompactSplitPartThjclGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet0.core.parameters p X model_packet0.core.orders model_packet0.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet0.core.signs i (model_packet0.core.orders i 0))
    (bank : ∀ j,(model_packet0.bank j).eval (chartPoint p X)≤(model_packet0.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).Contains X model_packet0.core.orders model_packet0.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet0.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet0,(fun j => Fin.elim0 j),mainPos,?_⟩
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

private def supportWords_packet1 : Array ℕ := #[760494455169949745832582995865106029664152558131191790702738864473871912199365291047570644590658402154504003023139202006425284760160445449945400563421082749822451692099226117593696677945610483221258195966928540049782632237015138883269199775729083149902895259058571524358485898755180095379212558005397412245121034184209763827340581393589237400601548297405612982945882456350582430891179212387811741690942883860412315,
  737895075279268487900150521845777579979922996604488640613134315001253185969790179207487502134692780624117273818886821916097440138672960655192018095185774735973571520206583213465366312828610958732093626049970491486509113854358813402735886939692163419414153840609649866038009579613507288795369123428950190380682130447860776414513119450823292535728914561042259687322315073750980649432946987873683978755175129499261206,
  455864077505014042873712793564779651239121494791112823441671745350831567071999951858771119024630881876099015087735353541633366137638795938263726635398194680362522256245809680054623636386540526820767318545133885107863610768302859263579208764037390999661221360773396721587170741292996532098544959319241367400526553068688707493976847675866076326578982998071538187425841423795888800260965116699621580583304990582592191,
  483896826387560322197922362226306136699352905108282670392579363762259627414209064617166983619086536174182576398278865320084449120420315860316108578957199962763961500518910667724282093066921883514434590095800616613319082745438787558633045721673387993381853273313350866403737435839040580597231650001027901162498737412035788533924494828662415577000957294573015830078442983060317675385502437889394600616416883844352038,
  601528081150326489942418092268735225098930711894258861882237863580637287339541835007247314965829981524127982634989546479760048548192116208011871193897136716312062221706043669641491091822151686777182785190191850285348818851616802835723883903379327923734780128964233454421013371509839065533339327409065070913041468860996196721111750286626058181168874303723813485455124533513148822900210940285817328363729738266411978,
  467444208900818462045928992819826724443148844642719527041753420371930393449325583210039432429265421769008993272887771387284914978505751480944806494539273952247966444423165639672305489602864707965654835871456906459659134186906908188322889331134545797664610655056240714400363972556162268234312351183207716535467532442112478420349806312613591968219085530575119072704550441168781778234682425616227398910255173540351203,
  791060619902880268892573347652137098565556074923254180032398026984018023757867949460668056349106205786441303195056681969245382960457771309580051734994381883277768206983535923624171942591639548605715000800349032783213039261613838937552075523846200600822357697074939378066490514263630746972700191839626545545976474237372513867002770995701940640624153401726000461009359350821513662110979656213316603976205538370826244,
  10573013265718633667992224886024142324996922331031231386896580560336135118096639425906755736539109429166011160778974126053743905090467138253878748641286647958833212447330388875584000458981924331094380779502017850781671698697854272467]

private def model_packet1 : ClippedChartReplay 64 121 19 3 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,0,1]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords_packet1[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(29080839213/50000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 806466053794205163539611537444438141594996484662621742078662120296188614009914373165849475813520831828792304945068381528912612938721870060844613234515421413422701666972399736173061440341476994633585647745201280772219362817224611122074582972764290 (-1862670229412782904289/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1122102247299476882831081677122533347796732224767872017994716789442392386341072686720101368162838255867852033631602128873397570954053996894097721298824463615793063021375978912310704993254178129436282977435418908223971963494149269522099173236387970 (-1874431901922996208431/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1287223591047449655535423117442703406612638770310687845812104634914826729673086934805247143898686236499085525489507057494542544153442267798818398667900333603055987542827986478142229625915220784597262016386542244502237439113354879777634898824040706 (-7346342520554712747/1953125000000000000:ℚ) true))))
  (.split 0 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1935332375890905307026204601149388960929316877267513820592709706988859149646650862783908128954153660918457091716913672773118366802358554654454260432629998016291395006290448484288487412339317857680908019410376277920130125576405614387029854159581314 (-185886022485957284793/50000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1736533834545702612094688738810129996645126117584523900643626674086478195905942506375379110750488377805580716379686942181307086524533367837786730650300742977523750783690176047314685275312848748832783046745649129355736671822854023940913017309638786 (-187915561575278128959/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2003172598449436819198723310519360703579469819469196255929147423031103631815701159848999682417779762348599053375648313992474256874880548588289559410389543489226170591647766432894895695539132354566435676700592878215178763742358056394474762966851714 (-934598382391110495243/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2191619750654741252320121345422676104107299124312543295724796425947147727581816503678932911499848741497308171588547756958646591464942860044432303070957101984837306669871921365764213798818680769398176876647222861306047779197093194161926341281050754 (-58408687872374229237/15625000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1037596468730942518666267021543356202355243789428366608844551979777576847973868383976719996076183543540494596030192712613910026166602028043130442480615992820008111306619152229747582384871186941105365390333608538518229860481233765706489972857819394 (-1878375042401366959629/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931606284216425668427577714520015351373467377875307453734505910747573049835936076354508689974064490999845478608262150792264118272346400472340804228931500229522669054470691521859295896509779094213143563151632405156660991176546333956174053010997506 (-1853813803809073788717/500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1182675089487178631850805433204903050957281923113889423415542536029865461620224043861095171472133212622792841544906131472961604046442197663325852647475112581625005342401631906296788191317111438493385639652824254984956798095357094465023365184147714 (-469837748996169422529/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 968539281444547828985158357129569582696410499029694460985364239376054196088197968877866641611153643390491788855371625103339019959409741072124591864877151429454660168284154529477515944679702717318924892156765199553517208724294745046241151405719810 (-469847782114000624689/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1682369006321860205092150964943096906185223206824945295946422573506811470161282269693181733807986513909324094979135159462790578515841049048887164312034342447092745938638987016128098356453680004126213578177194875639924705860917858188176961003716738 (-2938193574781144731/781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2026448318657727847149107341912187897561248182598302349482872861357514139450068625467643089009094894661989416961314374879147311212877693106553409823386311013269236457046428347604763622026133669534032077774989044621680995688225482813835565182435586 (-935946543582413740131/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1509780997131081783810169473101469977415215422616632031571354944192856669442613534231984034407643985541798952240651020175604073658202748565542717173333201334730510639344620107919277716769288023090464565064248228468675115486943744833146522993594498 (-117136115490505982787/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2103540202866428615762152426278609603727257146611602996214539739835642107775740971917469241469335266520981524488786171788597535106000762905194483086603335524910611271781514131532071487537017924272369283524844732277658891027802100827172743525122177 (-930240303122617493079/250000000000000000000:ℚ) true)))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2021079030270308033591236922077749629396541519069649008839749672048406570676205484126750634799223378565468789829066097527369699901664941530822893204152216637037289808536526363173497671695223678126913718459599913139310234992332005342836698248020239 (-928020808418121994983/250000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1314927081214623772589887864829510884745840082638619176276083817223166920043641566116358245928415959325682117037021678924298556861375592186740134330648122556039532137476149728485437113507582232665184778944688161550833921733082286882101652147331202 (-3758898476232451527/1000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1789461068872028926117286183071406733867217612920766405916921848509871403421747073169835346078596482183387202300343266823543427946020042835871887515282643813738896585339711542436538520320940791910073796530378615290751459439689034777783635181412482 (-470743772868406784019/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2085938884799724598110390843787423508916841309793678217981288963038163947089271971418752710810513033952593906115162739125148919788381643372236408555344526198546772461314708770071668254219905411444538465154966961015669380757403021231305415575068802 (-469904529271214655057/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 573569162018314217723439784650571903438669658165700646808550077915263701986667876547968034155149600229969729914534838911487826753098084130382963693343789736457287278906903434549099433912032834598756003166985664241171923011526535006821850903498882 (-231946212545578314087/62500000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1268455109985677569773333080581073791168710839315116463992108506070958522487400552825213090225816637012630590106604289438196863203941594854413655139552013956532192685878573416542679842154596203972476740922470893291944243098187323870110659980873858 (-469640124154158093003/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1184783744863851660746645120563778316928041385274412302765329358751449007012690334077863683056634172350768574905158237890015068221517177862387615240529521785036286398532814995671495271783910132647655283191020101068303004054759668229275196817142018 (-14650432370626340787/3906250000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1846749731623018511583787923954010540813150376217210962145488591979850132108830524221991541116644806694381568419010809992520964810444613049278235778480514027104226903174598748352779083555817729359133881885163331684572981260774972823305069776617602 (-470272479537683822199/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 931793312533104336834211950713336322284615496413330386115679384453465712187060487206527660112544021199140896323367515767476127983107882707028307772978822603905633464569561566525463484175974356813015952716835820123814020216393059335979370082373895 (-235046759715709420029/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1663114958365331555079819832474248574395294184017954622095074653513501802883610032818228034440147300284102260986218195508203635108006071130693580372597489847148960225100605826776750925293740168298268568525346368906051170636515092193866851478692104 (-936879287560298989371/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1288302897742977406740978365865323826903071130732104931272425974827327611734306057315465018883544823406114891235736681634464076238264954969448745696620516750992582311184358830036893913126361556319000191505200820371496762447117064682087726151938306 (-940108831709314858851/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1064808870053907758186854728511902502893721244326773826347662358288367088868551092513303641790599402293671923334822574226776221721988372817597186407098987192386045912409189294244046639460694553910860311949231730047635002083173293333816565536121090 (-941143095086493308163/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1160391731317475231413166200443545992420172914502102692998808394769812624418325923476178615748243630983253079838469506016896156045686284934656464734185940848951680245010040421335144522362804541857045089615096588003540429576155479634130795592638722 (-233634223104181201287/62500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 731282706388396515010071250752919323964072389005711329336246150507863194548056376626099997277239123552451219879836306056606587238403821981440873026329308755336416385307052501940976827976434215560095242895742927370960405960090181332861155227771138 (-469233800766137971917/125000000000000000000:ℚ) true)))))

private theorem cap_checked_packet1 : ∀ j,ClippedCapPowers.Valid (model_packet1.capPower j) (model_packet1.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex_packet1 {n : ℕ} (start : ℕ) (bound : start+n≤121) (j : Fin n) :
    Fin 121 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64_packet1 : ∀ j : Fin 64,((model_packet1.core.support (supportIndex_packet1 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough121 : ∀ j : Fin 57,((model_packet1.core.support (supportIndex_packet1 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked_packet1 : ∀ j,((model_packet1.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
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
  by_cases h121 : j.val<121
  · let offset : Fin 57 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex_packet1 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough121 offset
    rwa [atIndex] at valid
  omega

private def packedTree0_packet1 : ClippedChartTree 121 19 3 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 806466053794205163539611537444438141594996484662621742078662120296188614009914373165849475813520831828792304945068381528912612938721870060844613234515421413422701666972399736173061440341476994633585647745201280772219362817224611122074582972764290 (-1862670229412782904289/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1122102247299476882831081677122533347796732224767872017994716789442392386341072686720101368162838255867852033631602128873397570954053996894097721298824463615793063021375978912310704993254178129436282977435418908223971963494149269522099173236387970 (-1874431901922996208431/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1287223591047449655535423117442703406612638770310687845812104634914826729673086934805247143898686236499085525489507057494542544153442267798818398667900333603055987542827986478142229625915220784597262016386542244502237439113354879777634898824040706 (-7346342520554712747/1953125000000000000:ℚ) true)))

private theorem packedTree0OK_packet1 : packedTree0_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1935332375890905307026204601149388960929316877267513820592709706988859149646650862783908128954153660918457091716913672773118366802358554654454260432629998016291395006290448484288487412339317857680908019410376277920130125576405614387029854159581314 (-185886022485957284793/50000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1736533834545702612094688738810129996645126117584523900643626674086478195905942506375379110750488377805580716379686942181307086524533367837786730650300742977523750783690176047314685275312848748832783046745649129355736671822854023940913017309638786 (-187915561575278128959/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2003172598449436819198723310519360703579469819469196255929147423031103631815701159848999682417779762348599053375648313992474256874880548588289559410389543489226170591647766432894895695539132354566435676700592878215178763742358056394474762966851714 (-934598382391110495243/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2191619750654741252320121345422676104107299124312543295724796425947147727581816503678932911499848741497308171588547756958646591464942860044432303070957101984837306669871921365764213798818680769398176876647222861306047779197093194161926341281050754 (-58408687872374229237/15625000000000000000:ℚ) true)))

private theorem packedTree1OK_packet1 : packedTree1_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1037596468730942518666267021543356202355243789428366608844551979777576847973868383976719996076183543540494596030192712613910026166602028043130442480615992820008111306619152229747582384871186941105365390333608538518229860481233765706489972857819394 (-1878375042401366959629/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1931606284216425668427577714520015351373467377875307453734505910747573049835936076354508689974064490999845478608262150792264118272346400472340804228931500229522669054470691521859295896509779094213143563151632405156660991176546333956174053010997506 (-1853813803809073788717/500000000000000000000:ℚ) true))

private theorem packedTree2OK_packet1 : packedTree2_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1182675089487178631850805433204903050957281923113889423415542536029865461620224043861095171472133212622792841544906131472961604046442197663325852647475112581625005342401631906296788191317111438493385639652824254984956798095357094465023365184147714 (-469837748996169422529/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 968539281444547828985158357129569582696410499029694460985364239376054196088197968877866641611153643390491788855371625103339019959409741072124591864877151429454660168284154529477515944679702717318924892156765199553517208724294745046241151405719810 (-469847782114000624689/125000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1682369006321860205092150964943096906185223206824945295946422573506811470161282269693181733807986513909324094979135159462790578515841049048887164312034342447092745938638987016128098356453680004126213578177194875639924705860917858188176961003716738 (-2938193574781144731/781250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2026448318657727847149107341912187897561248182598302349482872861357514139450068625467643089009094894661989416961314374879147311212877693106553409823386311013269236457046428347604763622026133669534032077774989044621680995688225482813835565182435586 (-935946543582413740131/250000000000000000000:ℚ) true)))

private theorem packedTree3OK_packet1 : packedTree3_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree4_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1509780997131081783810169473101469977415215422616632031571354944192856669442613534231984034407643985541798952240651020175604073658202748565542717173333201334730510639344620107919277716769288023090464565064248228468675115486943744833146522993594498 (-117136115490505982787/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2103540202866428615762152426278609603727257146611602996214539739835642107775740971917469241469335266520981524488786171788597535106000762905194483086603335524910611271781514131532071487537017924272369283524844732277658891027802100827172743525122177 (-930240303122617493079/250000000000000000000:ℚ) true))

private theorem packedTree4OK_packet1 : packedTree4_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree5_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 true packedTree3_packet1 packedTree4_packet1

private theorem packedTree5OK_packet1 : packedTree5_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK_packet1,packedTree4OK_packet1⟩

private def packedTree6_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 true packedTree2_packet1 packedTree5_packet1

private theorem packedTree6OK_packet1 : packedTree6_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK_packet1,packedTree5OK_packet1⟩

private def packedTree7_packet1 : ClippedChartTree 121 19 3 :=
  .split 0 false packedTree1_packet1 packedTree6_packet1

private theorem packedTree7OK_packet1 : packedTree7_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK_packet1,packedTree6OK_packet1⟩

private def packedTree8_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 false packedTree0_packet1 packedTree7_packet1

private theorem packedTree8OK_packet1 : packedTree8_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK_packet1,packedTree7OK_packet1⟩

private def packedTree9_packet1 : ClippedChartTree 121 19 3 :=
  .leaf (decodeClippedLeaf 16 2021079030270308033591236922077749629396541519069649008839749672048406570676205484126750634799223378565468789829066097527369699901664941530822893204152216637037289808536526363173497671695223678126913718459599913139310234992332005342836698248020239 (-928020808418121994983/250000000000000000000:ℚ) true)

private theorem packedTree9OK_packet1 : packedTree9_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree10_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1314927081214623772589887864829510884745840082638619176276083817223166920043641566116358245928415959325682117037021678924298556861375592186740134330648122556039532137476149728485437113507582232665184778944688161550833921733082286882101652147331202 (-3758898476232451527/1000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1789461068872028926117286183071406733867217612920766405916921848509871403421747073169835346078596482183387202300343266823543427946020042835871887515282643813738896585339711542436538520320940791910073796530378615290751459439689034777783635181412482 (-470743772868406784019/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2085938884799724598110390843787423508916841309793678217981288963038163947089271971418752710810513033952593906115162739125148919788381643372236408555344526198546772461314708770071668254219905411444538465154966961015669380757403021231305415575068802 (-469904529271214655057/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 573569162018314217723439784650571903438669658165700646808550077915263701986667876547968034155149600229969729914534838911487826753098084130382963693343789736457287278906903434549099433912032834598756003166985664241171923011526535006821850903498882 (-231946212545578314087/62500000000000000000:ℚ) true))

private theorem packedTree10OK_packet1 : packedTree10_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree11_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1268455109985677569773333080581073791168710839315116463992108506070958522487400552825213090225816637012630590106604289438196863203941594854413655139552013956532192685878573416542679842154596203972476740922470893291944243098187323870110659980873858 (-469640124154158093003/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1184783744863851660746645120563778316928041385274412302765329358751449007012690334077863683056634172350768574905158237890015068221517177862387615240529521785036286398532814995671495271783910132647655283191020101068303004054759668229275196817142018 (-14650432370626340787/3906250000000000000:ℚ) true))

private theorem packedTree11OK_packet1 : packedTree11_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree12_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1846749731623018511583787923954010540813150376217210962145488591979850132108830524221991541116644806694381568419010809992520964810444613049278235778480514027104226903174598748352779083555817729359133881885163331684572981260774972823305069776617602 (-470272479537683822199/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 931793312533104336834211950713336322284615496413330386115679384453465712187060487206527660112544021199140896323367515767476127983107882707028307772978822603905633464569561566525463484175974356813015952716835820123814020216393059335979370082373895 (-235046759715709420029/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1663114958365331555079819832474248574395294184017954622095074653513501802883610032818228034440147300284102260986218195508203635108006071130693580372597489847148960225100605826776750925293740168298268568525346368906051170636515092193866851478692104 (-936879287560298989371/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1288302897742977406740978365865323826903071130732104931272425974827327611734306057315465018883544823406114891235736681634464076238264954969448745696620516750992582311184358830036893913126361556319000191505200820371496762447117064682087726151938306 (-940108831709314858851/250000000000000000000:ℚ) true))

private theorem packedTree12OK_packet1 : packedTree12_packet1.check model_packet1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 1 false true)=true := by
  decide +kernel

private def packedTree13_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 false packedTree11_packet1 packedTree12_packet1

private theorem packedTree13OK_packet1 : packedTree13_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK_packet1,packedTree12OK_packet1⟩

private def packedTree14_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1064808870053907758186854728511902502893721244326773826347662358288367088868551092513303641790599402293671923334822574226776221721988372817597186407098987192386045912409189294244046639460694553910860311949231730047635002083173293333816565536121090 (-941143095086493308163/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1160391731317475231413166200443545992420172914502102692998808394769812624418325923476178615748243630983253079838469506016896156045686284934656464734185940848951680245010040421335144522362804541857045089615096588003540429576155479634130795592638722 (-233634223104181201287/62500000000000000000:ℚ) true))

private theorem packedTree14OK_packet1 : packedTree14_packet1.check model_packet1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree15_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 true packedTree13_packet1 packedTree14_packet1

private theorem packedTree15OK_packet1 : packedTree15_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK_packet1,packedTree14OK_packet1⟩

private def packedTree16_packet1 : ClippedChartTree 121 19 3 :=
  .leaf (decodeClippedLeaf 16 731282706388396515010071250752919323964072389005711329336246150507863194548056376626099997277239123552451219879836306056606587238403821981440873026329308755336416385307052501940976827976434215560095242895742927370960405960090181332861155227771138 (-469233800766137971917/125000000000000000000:ℚ) true)

private theorem packedTree16OK_packet1 : packedTree16_packet1.check model_packet1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree17_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 true packedTree15_packet1 packedTree16_packet1

private theorem packedTree17OK_packet1 : packedTree17_packet1.check model_packet1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK_packet1,packedTree16OK_packet1⟩

private def packedTree18_packet1 : ClippedChartTree 121 19 3 :=
  .split 0 false packedTree10_packet1 packedTree17_packet1

private theorem packedTree18OK_packet1 : packedTree18_packet1.check model_packet1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK_packet1,packedTree17OK_packet1⟩

private def packedTree19_packet1 : ClippedChartTree 121 19 3 :=
  .split 1 false packedTree9_packet1 packedTree18_packet1

private theorem packedTree19OK_packet1 : packedTree19_packet1.check model_packet1 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK_packet1,packedTree18OK_packet1⟩

private def packedTree20_packet1 : ClippedChartTree 121 19 3 :=
  .split 2 true packedTree8_packet1 packedTree19_packet1

private theorem packedTree20OK_packet1 : packedTree20_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK_packet1,packedTree19OK_packet1⟩

private theorem tree_checked_packet1 : tree_packet1.check model_packet1 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true)=true := by
  rw [show tree_packet1=packedTree20_packet1 from rfl]
  exact packedTree20OK_packet1

private theorem numeric310Collision54S0CompactSplitPartThjdGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model_packet1.core.parameters p X model_packet1.core.orders model_packet1.core.signs)
    (mainPos : ∀ i,0<signedPair X model_packet1.core.signs i (model_packet1.core.orders i 0))
    (bank : ∀ j,(model_packet1.bank j).eval (chartPoint p X)≤(model_packet1.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).Contains X model_packet1.core.orders model_packet1.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model_packet1.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked_packet1,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model_packet1,asRow,Row.eval]
    simp
  exact tree_packet1.sound ⟨hCore,cap_checked_packet1,bank⟩ ranges tree_checked_packet1


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,1,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,1,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 3 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 3 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true).Contains X (![![0,1,2],![0,1,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool)),
False) ∧
  (∀ (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,1,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,1,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 3 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 3 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true).Contains X (![![0,1,2],![0,1,2],![2,0,1]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,false],![true,true,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  ⟨@HlawkaSchatten.MiddlePrimal.numeric310Collision54S0CompactSplitPartThjclGrouped4Support16, @HlawkaSchatten.MiddlePrimal.numeric310Collision54S0CompactSplitPartThjdGrouped4Support16⟩

#print axioms solution
