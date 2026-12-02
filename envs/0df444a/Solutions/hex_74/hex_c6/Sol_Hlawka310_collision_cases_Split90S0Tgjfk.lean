-- Prove2me | solution 1 for Hlawka310.collision_cases_Split90S0Tgjfk
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T17:24:48.870277+00:00
-- url     : https://prove2.me/submissions/fd417201-f7ab-401f-aab9-c38a12491e2e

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

private def gridExponents310SharedP63D20N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10229753962435, 10229753962438), (10461157906628, 10461157906631), (10694198412365, 10694198412368),
  (10928862367981, 10928862367984), (11165136958817, 11165136958820), (11403009656264, 11403009656267), (11642468207377, 11642468207380),
  (11883500624990, 11883500624993), (12126095178334, 12126095178337), (12370240384102, 12370240384105), (12615924997943, 12615924997946),
  (12863138006361, 12863138006364), (13111868618990, 13111868618993), (13362106261225, 13362106261228), (13613840567188, 13613840567191),
  (13867061373011, 13867061373014), (14121758710415, 14121758710418), (14377922800571, 14377922800574), (14635544048226, 14635544048229),
  (14894613036080, 14894613036083), (15155120519401, 15155120519404), (15417057420863, 15417057420866), (15680414825598, 15680414825601),
  (15945183976452, 15945183976455), (16211356269424, 16211356269427), (16478923249297, 16478923249300), (16747876605434, 16747876605437),
  (17018208167742, 17018208167745), (17289909902786, 17289909902789), (17562973910056, 17562973910059), (17837392418375, 17837392418378),
  (18113157782437, 18113157782440), (18390262479476, 18390262479479), (18668699106056, 18668699106059), (18948460374977, 18948460374980),
  (19229539112288, 19229539112291), (19511928254415, 19511928254418), (19795620845381, 19795620845384), (20080610034126, 20080610034129),
  (20366889071920, 20366889071923), (20654451309860, 20654451309863), (20943290196458, 20943290196461), (21233399275306, 21233399275309),
  (21524772182815, 21524772182818), (21817402646036, 21817402646039), (22111284480544, 22111284480547), (22406411588394, 22406411588397),
  (22702777956146, 22702777956149), (23000377652941, 23000377652944), (23299204828651, 23299204828654), (23599253712079, 23599253712082),
  (23900518609210, 23900518609213), (24202993901529, 24202993901532), (24506674044376, 24506674044379), (24811553565359, 24811553565362),
  (25117627062811, 25117627062814), (25424889204293, 25424889204296), (25733334725138, 25733334725141), (26042958427047, 26042958427050),
  (26353755176711, 26353755176714), (26665719904484, 26665719904487), (26978847603089, 26978847603092), (27293133326361, 27293133326364),
  (27608572188023, 27608572188026)
]

private def supportGrid310SharedP63D20N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP63D20N64[i.val]!⟩

private theorem supportGridValid310SharedP63D20N64 : supportGrid310SharedP63D20N64.Valid (63/43:ℚ) (63/43:ℚ) := by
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

private def supportWords : Array ℕ := #[598588131418648401211938687067542093508462788113629255190647930869427551328523105394081234148570816457514134404561871652192185651635472194950638711081497694831349112340386954330904158387838005511071685738034578251222794569776093089808270712190092705358116394462658730092177654026397333222523768448985833439791584580963355970933845032435264347331035874856156451003185287446770491822273991646426557956660580173935247,
  663207334176295580368323026718875287881557590197991418667982958890004209269633592630820130332078059683153631052106245333860446054358264852976500375276513711104035704562882948858461780775911806961817634391850490445751946117429957860658217929997309155544251765013720491402912251171142878842798050326676877401547401822582923859464788881288913929009013279323394670640653032264743170972477768843340225110416556656654694,
  733732205464590079329009936854763935022811673493471926158146780346051898497287882501457083234548412569810579061450811559779427918287957929018715577278346802448056828950710399024815739065848042764435849389954446598225289296379062996702294783352245842980167666956333305527902856140853822272683260956177184087049285735026547575865914364626265027097357569304016104814671278328196513021444342198305619358468683191480254,
  1064729597956630060953320955468259559728123817143997893966305069827168208808705821361472088803981211594851280208348344301082758175753204045933472936618692983474984670983451898557817296597095311510559435329325580745583934115433613325775615241254493903033963090959930882950579023071528121572982566166881349597701607828017862278230352418194306049083011901249337542680626533225926536669093283394213064480433808210505452,
  800672689289287661895495899555604711118083169672121438213572715762337891353649799336732058700520742629953435888143203414958826960786899262222910792254693603474677353813344446586528516869168323434207218943165238376877208437768038908473246141172055148239125099663686067647011146050609484808415926225486360494123587332801370742131860862466203899600457033596216794746723780658101322992475002700446913557055887339554570,
  662082824033498046024421021677189993996587265034114996660135427622583241142812519699366206332615476752543768122207910975661342131648077380170499802863103858444090877251683558546913689111243815749934712724088239707282279693703613909826665633396619566973787230516803379691822243337772770701612430900064885069686450908222371704043384940198120278913794351472408989764207134822132257130639639780090652950233027602060030,
  720311262273765988344336325567372750492197398282422333075171271445438740798600181674455239596045309371677358057079561148146353866070795589715337229996749030032099365653015087010060804958505800841799162699442493779239668445948169685589064422550646085182365531512377913630945382728270887949253058313860162991254248743085818452543985454478202786157818955246294754417506602828395234398290518846888261124709601321863684,
  587925946095562495662276997137975193226237670648276462455284653311319645839697928398387015164287551998184698087391710535879717949114177171040226817033531785048499062899929460041390469346018931425091158075758215923502225926904233012395492273042558293098112586966893559841434173441445182750207508662692181369229719546452927008700594658487008236214021215538015701773195871038594172772119455253324400886859636997486945,
  614376867433542860192810173961100888337954478190511083183117145073586834035787782264873106810456170495892977372748445662540150881591894418989844158679935405004485535209768367307669586311005759097165192311887507263127782461654238900709965586366321659098957530867229763356005286130747605528703422294409512055918648473392246081523699898517214065489328923395311262519125989406054831645044607430187667271121130633424472,
  907763436424200618961130369356951711822643740236064767203374156249006150420211575725319329568272162501695532300530978761472635685287899531358876073060696691580721448600641091443782026332682864182044735923080233180932194139736476932413470745502390486742522898430156003902089575150316413553487867270841616505492668390081998259050144329887468652346567549676385030901487759432506737028168705891594921221942121922992652,
  16623163404684984644733749929317862239276802091723196753719201538480476999688378442044264299142251061142590085562150093556666354610323266756621935872214890631335048227466762714514337055651820470183890860160579031452839544768673821298407116571007328648705805425011491943949809430065404454335194341068171286388663]

private def model : ClippedChartReplay 64 172 21 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N64 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4380352287883/5000000000000:ℚ),(32149048367/100000000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(17327785521/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7199695345519/10000000000000:ℚ),(1326489962657/2500000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394319721461/2000000000000:ℚ),(1326489962657/2500000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4249228148491/5000000000000:ℚ),(32149048367/100000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 172 21 4 :=
  .split 0 true
  (.split 1 true
  (.split 2 true
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 636313458734242322076845811331617159998344955216026486570255461190650609490368223602190334345065333246292287732528022963810297827210617145884397894618015373062483707217222436777531590764606300324415313268641402715124682037761496807835823555211520 (-374165516217955268151/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 736565701292159359240339620845072508385995187354471066842993469934267987365474647481165300341223346826438394537306297365477127786068611151094247795860785512062940107143799442544550954329287045413449030421831141576379488422219693252296365517435136 (-187483946366619990531/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 751554512141606335897020490999325568967131364996360975631679164152793557405749205715703265832026796288542243050636194559416955513340243935355743877011191378225085611854484388217289118416313136035856294872461607065185771748887449629977915532136704 (-375338779046322289047/100000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3075067274996954586394046657954084201377432733979794999232831438007392159957963080263497085994355924619521015161617155953273771926099034258262808590094877714925885341966711411847692561763762499263178470866198629750368694138766659936505640755875968 (-1876623422824655766663/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1897837271186086598849886054545355301649405874934855807278522980451483590576571228846790911705218663593269878145167536037650342017509700835176444947389563695099311116029981117694541255889384898468336809104053100815011486497814004597558643695280259 (-1880277111700927633623/500000000000000000000:ℚ) true))))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 492190708265731967658429114747436448296559843461293705257357720743483300257872027456132456437720332872251575097554062284470935675783209568424283909291081458025962477931821197360480139112113018978025989128107180178688450407942844993096267275432192 (-376582674899555252313/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 543852764994214025769817120789688265844830954348030207933055994565904359707525542102290563911005409525003131346533904578749010806290444287508483041073288055718510841811393432633075454094483839835966561239858997935546215493204039173822835308015872 (-1881675132985964935041/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2240618717025229131576148962200522632435519454512166217094422688259113946077580367563216013080978438306747674644144957692589797382599125104228076394984024713921610621540395841533476977747031733658025235772875901029723232502079361957441431739216000 (-939628190568165574071/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1693934807590347199184042030562301114924350743378592597653089247111474750234464771443769828173486031966187612016421584315399985846024776257213691971826536175319963702414987213381582421303764208474857599807263511319646084262463485056995222110748933 (-1882942472203757874237/500000000000000000000:ℚ) true)))))
  (.split 0 false
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1177207552074599983738917816595418848663140125075708294612082205918839822777691707952841402577466607290763180357978880851369724945086567496300548202747239673903990786360570553928449488868652857907998566925753469461297248923561192142059435051933826 (-1875038281311649234083/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1099929666728925010217501054253758069973940793843199607771183185324391141401384868256846766632098387825122207130687924914400809585500844224390973834361463603497521590127376980455380756327164008757083085801028706346885544679566569019001051781935360 (-733240212154893963/195312500000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 622771580969798979628398352317051056420214972501518290431815023916406803350938838062992156312719747317634257055752224902634463031212557967394860446023675485067272996909825825228157640237371605604821001607558160341828274323681062796492221600915712 (-117664211108541457563/31250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 548246699989237034638327856406687315729342837652489864245844282897030402759015580744310765860472141412941632584727048477648469592923970661824479810816286375480841071042094114085272804844349704462566996441019551793579292200475198919506495212900608 (-1874319640150462714089/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 577377067104253315451826684230658753899855000745434592578147305478405093483545002504746566892577027951258392658112692175002277168919472735587984202651107916538018056816883837741450451931616557112262608464677533537376188654644239822469767727235201 (-1851825592922664040761/500000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2791334769578287544773046823836563801338197624946345976526610848385058140885124834343148401280923078110606988673376886682051930580186155138172030819411409081349689560726121093294311906798782172990951827961582684984969275423287566000840072947568770 (-468638198432435657373/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955268176229333240220791517086838360539955737145793623131710732920326297300652236504556265104066557269729909934740774346596285250675052929456523035744964131374018788429294054043708906555592452795780507697141977492919860282028145837837239983988866 (-235116892475364711663/62500000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1412728646139937334475216191073394289214485960838120255145480760903769615169985426505728247559892383180962997947202473474121298716671779371439953379171024634564083808529024148008562244210245397233631594276079909216776076510798207445494541324189957 (-941321622824859141711/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2831465719550878354141167134721599815496736218225165005281743378454122167284361043664900439384505907571866244400193109887713712007497074876416674223438360027246371410636733842984788865245397004908603002868754158242339183955558577786982335104561280 (-233622283655265481203/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1077163424498396554787487688372079821137159700159962321865655901591801049535393697810596752111724876678770782492961064613960654776980666500175185099130347790638151666301552226555471396920641601038386414528873385722629498348207175788985834959773957 (-1864311243790581148467/500000000000000000000:ℚ) true)))))))
  (.split 0 false
  (.split 2 true
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1907389722799814560957191065144392719241255337642463019168632158180429071647350738866465440823560765881492854282429178314434689720356452294541975327458018493351085204531649922699133075301826135069725160927361579014254110973345745148831741608595586 (-935586844878403968981/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2536921028729296832114215041140742514404752369811967405222387475354269886465214082582458328722923710002667515190184814591923737896778378907284286621622572046281115662772676093627925059502031981927614800504707074566591049904220783040076994202652802 (-375483591474323237817/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1941224895035855328436746740903359361549448416406479438004323027592108181147816373826420113023696253854169436625130443525841764471934586816326327793968459777042339364073592414564100009552751477746273363358702118266923915815716010923929733424939138 (-14960038830271258479/4000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1931426013404355574734506430497867904110555947457923242437579935985528222242693862578098868237090436780304489229195290409663057726260447851531905102048572516021625893973207291921270617895767525913169724724989179627908966607308875485016301629632642 (-941107157259930080241/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2688078534424494817024377075742387723532884286724998502947809243920094634096133798658559263437794675955221674907591596418232388266817403159908705337197620424474728076444448509137704963483290218818741259941354671605828236525035821575810152672235650 (-933157729294610801781/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291720582400555416323614932579686156591155906041833231800109945167067857094059029537481145203678291113095030289185603942950709105263846835518643746689861071756176168414601671720665465181351376790436999490847987963558347557457801890348001451597954 (-371587544350679013063/100000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2488796483892114154157442631088686280260401342645113771377293300155713486854298897158004337317558858895918507445206113558910015073308174119041406735288952592461501217975106466460039672879580913189508160935857183069161098104378972765386827074191635 (-1876035406692150716721/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1889563619715314095437381833754496499739343999748161798368547478553093649808656491201994785928315565171200200197642055799372087168632347249118984082021464827392797166721999554911015363213502478489084034877292220046081471664728539162514713915248915 (-1882310814003227886687/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2835147531442014398555575103261122756976964584822690634298478347639357132777529436375383191868944312108336554007890421705843064805093240454141568376867187990795522689588212635590530670260758656084060058232117944629962012721337965440141040477954178 (-470418210183788571/125000000000000000:ℚ) true)))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2743364552809522213639441677723583508776416289490240850114379719859264892379050378921358471245613274167426454341913582764730879077487933272729332893083453594193512784239460251258684074894309922518780184786775873344366297204771319045064804867670291 (-930367333152648727383/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2777050892879666397348977936822550419490061199660792536635286131188723444708137577760849904428394388954747553415092579674797175836351597995181757428688058146893187073681146179907457018109658743652666163558526193732575024111950593983154073101603091 (-93822146928339929721/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2799618162601395082402653505207749393372113685838206898892500453916456530890897106331431600653236188243724378967744010957665257237512310864714845997964800183162120558702791282847505917686801721735659965248472084776939409145334824393770574291128595 (-467702182169626024977/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1327354150316069888533331980579013130956918850459430465786653189326456218075803646648993680852404125473925988596638557276702887636241855099644101097831047721991844522535300644400771363737915375321470424659359879968092385951841218235957850323980563 (-468835943661315474159/125000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤172) (j : Fin n) :
    Fin 172 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough172 : ∀ j : Fin 44,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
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
  by_cases h172 : j.val<172
  · let offset : Fin 44 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough172 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 172 21 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 636313458734242322076845811331617159998344955216026486570255461190650609490368223602190334345065333246292287732528022963810297827210617145884397894618015373062483707217222436777531590764606300324415313268641402715124682037761496807835823555211520 (-374165516217955268151/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 736565701292159359240339620845072508385995187354471066842993469934267987365474647481165300341223346826438394537306297365477127786068611151094247795860785512062940107143799442544550954329287045413449030421831141576379488422219693252296365517435136 (-187483946366619990531/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 751554512141606335897020490999325568967131364996360975631679164152793557405749205715703265832026796288542243050636194559416955513340243935355743877011191378225085611854484388217289118416313136035856294872461607065185771748887449629977915532136704 (-375338779046322289047/100000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 172 21 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 3075067274996954586394046657954084201377432733979794999232831438007392159957963080263497085994355924619521015161617155953273771926099034258262808590094877714925885341966711411847692561763762499263178470866198629750368694138766659936505640755875968 (-1876623422824655766663/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1897837271186086598849886054545355301649405874934855807278522980451483590576571228846790911705218663593269878145167536037650342017509700835176444947389563695099311116029981117694541255889384898468336809104053100815011486497814004597558643695280259 (-1880277111700927633623/500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 172 21 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 172 21 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 492190708265731967658429114747436448296559843461293705257357720743483300257872027456132456437720332872251575097554062284470935675783209568424283909291081458025962477931821197360480139112113018978025989128107180178688450407942844993096267275432192 (-376582674899555252313/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 543852764994214025769817120789688265844830954348030207933055994565904359707525542102290563911005409525003131346533904578749010806290444287508483041073288055718510841811393432633075454094483839835966561239858997935546215493204039173822835308015872 (-1881675132985964935041/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2240618717025229131576148962200522632435519454512166217094422688259113946077580367563216013080978438306747674644144957692589797382599125104228076394984024713921610621540395841533476977747031733658025235772875901029723232502079361957441431739216000 (-939628190568165574071/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1693934807590347199184042030562301114924350743378592597653089247111474750234464771443769828173486031966187612016421584315399985846024776257213691971826536175319963702414987213381582421303764208474857599807263511319646084262463485056995222110748933 (-1882942472203757874237/500000000000000000000:ℚ) true)))

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 172 21 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 172 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1177207552074599983738917816595418848663140125075708294612082205918839822777691707952841402577466607290763180357978880851369724945086567496300548202747239673903990786360570553928449488868652857907998566925753469461297248923561192142059435051933826 (-1875038281311649234083/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1099929666728925010217501054253758069973940793843199607771183185324391141401384868256846766632098387825122207130687924914400809585500844224390973834361463603497521590127376980455380756327164008757083085801028706346885544679566569019001051781935360 (-733240212154893963/195312500000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 172 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 622771580969798979628398352317051056420214972501518290431815023916406803350938838062992156312719747317634257055752224902634463031212557967394860446023675485067272996909825825228157640237371605604821001607558160341828274323681062796492221600915712 (-117664211108541457563/31250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 548246699989237034638327856406687315729342837652489864245844282897030402759015580744310765860472141412941632584727048477648469592923970661824479810816286375480841071042094114085272804844349704462566996441019551793579292200475198919506495212900608 (-1874319640150462714089/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 577377067104253315451826684230658753899855000745434592578147305478405093483545002504746566892577027951258392658112692175002277168919472735587984202651107916538018056816883837741450451931616557112262608464677533537376188654644239822469767727235201 (-1851825592922664040761/500000000000000000000:ℚ) true)))

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 172 21 4 :=
  .split 2 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 172 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 2791334769578287544773046823836563801338197624946345976526610848385058140885124834343148401280923078110606988673376886682051930580186155138172030819411409081349689560726121093294311906798782172990951827961582684984969275423287566000840072947568770 (-468638198432435657373/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1955268176229333240220791517086838360539955737145793623131710732920326297300652236504556265104066557269729909934740774346596285250675052929456523035744964131374018788429294054043708906555592452795780507697141977492919860282028145837837239983988866 (-235116892475364711663/62500000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 172 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1412728646139937334475216191073394289214485960838120255145480760903769615169985426505728247559892383180962997947202473474121298716671779371439953379171024634564083808529024148008562244210245397233631594276079909216776076510798207445494541324189957 (-941321622824859141711/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2831465719550878354141167134721599815496736218225165005281743378454122167284361043664900439384505907571866244400193109887713712007497074876416674223438360027246371410636733842984788865245397004908603002868754158242339183955558577786982335104561280 (-233622283655265481203/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1077163424498396554787487688372079821137159700159962321865655901591801049535393697810596752111724876678770782492961064613960654776980666500175185099130347790638151666301552226555471396920641601038386414528873385722629498348207175788985834959773957 (-1864311243790581148467/500000000000000000000:ℚ) true)))

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 172 21 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 172 21 4 :=
  .split 0 false packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 172 21 4 :=
  .split 1 true packedTree4 packedTree11

private theorem packedTree12OK : packedTree12.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 172 21 4 :=
  .split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1907389722799814560957191065144392719241255337642463019168632158180429071647350738866465440823560765881492854282429178314434689720356452294541975327458018493351085204531649922699133075301826135069725160927361579014254110973345745148831741608595586 (-935586844878403968981/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2536921028729296832114215041140742514404752369811967405222387475354269886465214082582458328722923710002667515190184814591923737896778378907284286621622572046281115662772676093627925059502031981927614800504707074566591049904220783040076994202652802 (-375483591474323237817/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1941224895035855328436746740903359361549448416406479438004323027592108181147816373826420113023696253854169436625130443525841764471934586816326327793968459777042339364073592414564100009552751477746273363358702118266923915815716010923929733424939138 (-14960038830271258479/4000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 2 true false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 172 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1931426013404355574734506430497867904110555947457923242437579935985528222242693862578098868237090436780304489229195290409663057726260447851531905102048572516021625893973207291921270617895767525913169724724989179627908966607308875485016301629632642 (-941107157259930080241/250000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2688078534424494817024377075742387723532884286724998502947809243920094634096133798658559263437794675955221674907591596418232388266817403159908705337197620424474728076444448509137704963483290218818741259941354671605828236525035821575810152672235650 (-933157729294610801781/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2291720582400555416323614932579686156591155906041833231800109945167067857094059029537481145203678291113095030289185603942950709105263846835518643746689861071756176168414601671720665465181351376790436999490847987963558347557457801890348001451597954 (-371587544350679013063/100000000000000000000:ℚ) true)))

private theorem packedTree14OK : packedTree14.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 172 21 4 :=
  .split 2 true packedTree13 packedTree14

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 172 21 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2488796483892114154157442631088686280260401342645113771377293300155713486854298897158004337317558858895918507445206113558910015073308174119041406735288952592461501217975106466460039672879580913189508160935857183069161098104378972765386827074191635 (-1876035406692150716721/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1889563619715314095437381833754496499739343999748161798368547478553093649808656491201994785928315565171200200197642055799372087168632347249118984082021464827392797166721999554911015363213502478489084034877292220046081471664728539162514713915248915 (-1882310814003227886687/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2835147531442014398555575103261122756976964584822690634298478347639357132777529436375383191868944312108336554007890421705843064805093240454141568376867187990795522689588212635590530670260758656084060058232117944629962012721337965440141040477954178 (-470418210183788571/125000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 172 21 4 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2743364552809522213639441677723583508776416289490240850114379719859264892379050378921358471245613274167426454341913582764730879077487933272729332893083453594193512784239460251258684074894309922518780184786775873344366297204771319045064804867670291 (-930367333152648727383/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2777050892879666397348977936822550419490061199660792536635286131188723444708137577760849904428394388954747553415092579674797175836351597995181757428688058146893187073681146179907457018109658743652666163558526193732575024111950593983154073101603091 (-93822146928339929721/25000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2799618162601395082402653505207749393372113685838206898892500453916456530890897106331431600653236188243724378967744010957665257237512310864714845997964800183162120558702791282847505917686801721735659965248472084776939409145334824393770574291128595 (-467702182169626024977/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1327354150316069888533331980579013130956918850459430465786653189326456218075803646648993680852404125473925988596638557276702887636241855099644101097831047721991844522535300644400771363737915375321470424659359879968092385951841218235957850323980563 (-468835943661315474159/125000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 172 21 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 172 21 4 :=
  .split 0 false packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 172 21 4 :=
  .split 0 true packedTree12 packedTree19

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree19OK⟩

private theorem tree_checked : tree.check model (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  rw [show tree=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Collision90S0CompactSplitPartTgjfkGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,1,2],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,false,false],![true,false,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,false,false],![true,false,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,1,2],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).Contains X (![![0,1,2],![0,1,2],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,false,false],![true,false,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision90S0CompactSplitPartTgjfkGrouped4Support16

#print axioms solution
