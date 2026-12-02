-- Prove2me | solution 1 for Hlawka310.collision_cases_Split36S0Te
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T16:32:33.97054+00:00
-- url     : https://prove2.me/submissions/8b80ebc3-6e1c-4e27-9b33-63a30985b1df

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

private def supportWords : Array ℕ := #[1225544462120165899059075000016583418013078578773262026885608461009201307534804809034896308350084869342200006746225770517203257290411445897673438749340684864984884247612376244602933204806667713296870882660582253955921338444208675096430833467677524822805187454282742913595454676131026827186032523984353296635601467272751538992395909986066483944472662015902956937937609947889157872607639947773722634899357923932865553,
  1223586329373733494939109087019554554865420082083591207253307132968524514839700113214666217405533794150180899755552982216054736724531424626479269598141418063922692205741519807348588105904079511438879658023939653232912297858191159201202104216295476923949819421690618201401347118328481169990544126752686169382378404576273990978460818466263327565651513145085717944111374044879971807255373263416654567067085868288109649,
  1185448989452485386621245649908558385069489613666775590622471548480661937184689427669855209466480124334576755541710876921387149459009480453022773568034579557474986655002033662139381333078657223446717150766201150246316173204278796632124197522899574535292294818682571704657850001939189947687678674978897292427784503975592466930153034849175807102991546558692662079690168374565301082806319878504577071538915550839643054,
  687872983886828504567135119758958298770111034222125482738441657242525359289773498045314240630597742397980436762150427095763216435894899464301170897947402213451782053197728364449254598219566970445473887667870822278385848247156826410366296728404521632228801829015578503793645547225354988942496362701866637372175446653515261237524218650898665021626817984425562177469096883514596024824011995681229220698037432409475966,
  1178530607121161346215215265935444772293295245346016466625030434873007769084714397537400742863154018699989250774174920841613413017057822884476005911597706746020709155853658714304352802441781031993035624284889873391413920683480824428595832286823621009060700602877203846842620312393747471007567176712270522934202958882150679362722324012897564795024474491782844406253090881233455215807765040195941861338601320515218509,
  1222156523077918000149337189866707886211766719107924154690899979676288278167240947582590405955056914678038011679044830464867992274320120652124483696498711691095094439982164290172868159949826222737921524314697488512999912808321908023865751468636399205216339954611718826549969212704800884483672384158578766869898441011772721126691937652057024134118872685122810847773031559747681862947987026364630280346875243288401360,
  1127377439088640474930895491915686965912103803081394787800731702675464688850089368824375407437096102126371809112458314929070609312577085186982884231945804866789312825870121326435731678014408534553008113359198324395254491682749501686429746513173781569169737547527978241102524384078157225746192393056053012502848240618496506491237562031499091554318791028372977946086713681413342945043819202531360583736177827021480940,
  1082613556813552001631934312830563901725257267446739046867358475912615331752527524251248839523228650011950061983882872626380683049091426039470590119601886139144390877517144677572373273862327533075877619075152560158032289665481206895199651431615762011825521328983005222392906927610141280382386341187008141334032304588160152976923813591488087767524696558087878910473467406720816906573516896060284102631175841853364603,
  244135173346019608223734296308264095259087813351093072344579882834467653578502328340686145132046224813539239325611375437824096936434418325407013724322189841121995733943377146541901626085846245038180551862935670510280185679882359071018285204316410300453924560730716611115495155548680042]

private def model : ClippedChartReplay 64 139 21 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,true,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N64 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9730556347717/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 139 21 4 :=
  .split 0 true
  (.split 0 false
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1462262434152419245535106165852655248637163542320489671625330650312584014653205740441202932351353196827273660612405783178412629827971869209340537864221192831036066295743435419670047800247827350628161755320409602080424268762971400313723534580809984 (-188271296199716544303/50000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2722183839385861902200596830748030096810680650751421324999933876344238297010886963160241537109583133786423649112099498511541694805338492695982911216325071546021078281162616382246049172148494187636951316172592487370269125675086203425845033754759426 (-1865667888609909210183/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 437524190096609764838678460793477752732153771051997875468031771088545614509342716289822262561473908370967978119485480375889580494052143278424894246940777351530069716086368030628681878482648994502048399109960690300659204222547693985031402588897540 (-940710297045709437711/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 178687263548658490811018160763964597358470377270948801163514466153451615679413478959978742183748325867169648597336987264383529051371833225649133578427902798639602489992840598154445579951347830542281708552570108106205486066104353605214020837187845 (-7529543656349544711/2000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 457175063052689211490982922790226830872693769672445632678208640985123924052361752240188733901150329175064833172177995515134644379031015034702833472091505727298513685947027280283897503031875009883349233355980242480514410958797132717156195442262273 (-75188620926722730129/20000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1406207927104002642471897108173029025512318923104806503714619630551189312088941609762544844796353139852872596886022195916710654497491358698403288982024543002896521230072727404556130927763002806730059672176776151189933469564142270657081469491085441 (-1860759667759059972891/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1317370569894165785496394932725252412944631609373690398162546349155491154925196679319214565521051199675225293632780333859728279505597943625384123667224551380279138784631446628369015855736255370712555607879568626131080668855292300137807251997753602 (-933908639216795017599/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 726087958488143678808427890606621485998091222210518269496513944642384499872808782070343587574235296039323158816238974095482877379738385739754591256580164880933353642264951808594887595175797776328295304255792739381116615824718856855921794193576195 (-375388930692786889107/100000000000000000000:ℚ) true))))))
  (.leaf (decodeClippedLeaf 12 7549251756981352737848470906718009081049552723882904456445552833046999811791255349969389076483220438100476378600084518389035800921072787578164860710393665413281904191507048949419507969 (-888728807525498098749/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 868403104012853750603441178234268391091567695750778720807117483500054342026106636701324212545354323236545436532103982736353395538289077862257404425784635529951599871482433288640702554445004414765906696358651176684387737716550920225366187801993473 (-470139113706661796163/125000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3193394082317790379647483679217589876448339941261975059780427754231320994474435181832719470351036435044659878206824522110104975933073151324000683372292965884067703273837291311031197588648790668109764528909648561484432505406630911465423821307359360 (-114938952751913644551/31250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2993214089873068767030799819440695741586892128995136240922200891757944111581307231512504549464025864791369673815839657170266080092223478581474231054261168359982652518143149269347206168161222881744998617802016564946187233172626089332477695675498763 (-940890002834606634621/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1939828753467039184288043122318088979858308653545981034676233527876320774959623844419993785701602644359225292480159106197266629595370226609695767986081917371066229857992674888470865250686762487756230619998821820808993943674808252978393951105876235 (-1882745601645251812941/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3241891176414478680547838563209046836170760275309666767353475061533414929112041754473724226716680740885924273584826002149976697393987270461864691868271756027895356715784598421056961417160403736554265540130774006520069429305526099884580390548549900 (-933475969536320019723/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2393664521057639613209409035365451258819369321387139030877093305057614041991358073696204136509748027885609674966278633779244304819655990324365502166254077331188817632737087002402888648977316926448154700332944219777869568381785227331144273520771200 (-185827336711217103627/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938756453396052078981237340273507914902692188413287290736694231438891357956991692739139403139145179399991616586526116826473442765502394431185006456785130113037916032363320410738533911394154617572275446251075940615305731060525637347889473440874763 (-938793096260235435273/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043181871856177907838030463134932148534832374534425909682795128539449787711576293218436356984733817639832020432764399829878321494826138946088359250245925022851302626578633562578275294206795414810681680024044695936115616954325577169881112019632396 (-921612184093592715813/250000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 892191610159191905283616427803507325153449061727333294537990310965409156624024724413896987216392215756285537307822287813030302590879535568503964293577089246439975742602914423907809623387106598654971852140139218038804571347098919550419351120695563 (-375115639372017141543/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3200035190270556686338293083031168526124479308425673718948534532834965580544872831850388040917817445121405958926730748090267948368644859975494523958631249919332095642202083323019708068211949700587812098228025969147159564952427812645468268020273280 (-1842847761923351391/500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 536170222584144619042764967092302651548474100251678424651358813512378372220263694144123385180078616686171101685759459184241235877354774480516763155321451891085875732503050694434597310297938387560071820478702790389626017860041892662376201669116171 (-23390921948986444287/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3184526091966825866890965445804527792145872197503349389326512023338067963268000064885291447475231554607759644635223882503995351632480034578900749762614619561492571981441334856604081979231271661696602932369399834220122027493727578305417499260678272 (-1833916310620522143/500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1580140218423222447317272886382199894201440172462740603088220424074812120405807510596693808286991977795328270302832166738028429813607204310452124862347145247709362130480604532453670403637127911845498266683113066202917929314496725271732386801811718 (-219827189881237636857/62500000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1157607079930737601591592138089669724422760766954016317993975742019189756230461039255683799954396082277483529426944038287718832762719716768449767038280011905039019548257691058938785449521151255517560554637832374268871539458398153006517872119099522 (-470693189592134216613/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2989803478631445227778207721586613127444936495892200650942742490327466966966703950511366118465518828283825730478013408086292261163145436144806004110857279967098989131257663610256389987153044597438438214373272026738490585888395059948016991553356051 (-117691409807999253/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1857638130347146667946249388032921291598831233541288628069008150645258679431574558392125724787443343401855309881327300353174378861919019561256679797251078642507806941631423864075961112204603227974004494521242197592065996609031154493072922919207187 (-937260983600582904819/250000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤139) (j : Fin n) :
    Fin 139 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough139 : ∀ j : Fin 11,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N64 (63/43:ℚ) := by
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
  by_cases h139 : j.val<139
  · let offset : Fin 11 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough139 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 139 21 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1462262434152419245535106165852655248637163542320489671625330650312584014653205740441202932351353196827273660612405783178412629827971869209340537864221192831036066295743435419670047800247827350628161755320409602080424268762971400313723534580809984 (-188271296199716544303/50000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2722183839385861902200596830748030096810680650751421324999933876344238297010886963160241537109583133786423649112099498511541694805338492695982911216325071546021078281162616382246049172148494187636951316172592487370269125675086203425845033754759426 (-1865667888609909210183/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 437524190096609764838678460793477752732153771051997875468031771088545614509342716289822262561473908370967978119485480375889580494052143278424894246940777351530069716086368030628681878482648994502048399109960690300659204222547693985031402588897540 (-940710297045709437711/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 178687263548658490811018160763964597358470377270948801163514466153451615679413478959978742183748325867169648597336987264383529051371833225649133578427902798639602489992840598154445579951347830542281708552570108106205486066104353605214020837187845 (-7529543656349544711/2000000000000000000:ℚ) true))))

private theorem packedTree0OK : packedTree0.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 139 21 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 457175063052689211490982922790226830872693769672445632678208640985123924052361752240188733901150329175064833172177995515134644379031015034702833472091505727298513685947027280283897503031875009883349233355980242480514410958797132717156195442262273 (-75188620926722730129/20000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1406207927104002642471897108173029025512318923104806503714619630551189312088941609762544844796353139852872596886022195916710654497491358698403288982024543002896521230072727404556130927763002806730059672176776151189933469564142270657081469491085441 (-1860759667759059972891/500000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1317370569894165785496394932725252412944631609373690398162546349155491154925196679319214565521051199675225293632780333859728279505597943625384123667224551380279138784631446628369015855736255370712555607879568626131080668855292300137807251997753602 (-933908639216795017599/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 726087958488143678808427890606621485998091222210518269496513944642384499872808782070343587574235296039323158816238974095482877379738385739754591256580164880933353642264951808594887595175797776328295304255792739381116615824718856855921794193576195 (-375388930692786889107/100000000000000000000:ℚ) true))))

private theorem packedTree1OK : packedTree1.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 139 21 4 :=
  .split 2 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 139 21 4 :=
  .leaf (decodeClippedLeaf 12 7549251756981352737848470906718009081049552723882904456445552833046999811791255349969389076483220438100476378600084518389035800921072787578164860710393665413281904191507048949419507969 (-888728807525498098749/250000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 139 21 4 :=
  .split 2 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 139 21 4 :=
  .leaf (decodeClippedLeaf 16 868403104012853750603441178234268391091567695750778720807117483500054342026106636701324212545354323236545436532103982736353395538289077862257404425784635529951599871482433288640702554445004414765906696358651176684387737716550920225366187801993473 (-470139113706661796163/125000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 139 21 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 139 21 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3193394082317790379647483679217589876448339941261975059780427754231320994474435181832719470351036435044659878206824522110104975933073151324000683372292965884067703273837291311031197588648790668109764528909648561484432505406630911465423821307359360 (-114938952751913644551/31250000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2993214089873068767030799819440695741586892128995136240922200891757944111581307231512504549464025864791369673815839657170266080092223478581474231054261168359982652518143149269347206168161222881744998617802016564946187233172626089332477695675498763 (-940890002834606634621/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1939828753467039184288043122318088979858308653545981034676233527876320774959623844419993785701602644359225292480159106197266629595370226609695767986081917371066229857992674888470865250686762487756230619998821820808993943674808252978393951105876235 (-1882745601645251812941/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 3241891176414478680547838563209046836170760275309666767353475061533414929112041754473724226716680740885924273584826002149976697393987270461864691868271756027895356715784598421056961417160403736554265540130774006520069429305526099884580390548549900 (-933475969536320019723/250000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 139 21 4 :=
  .split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2393664521057639613209409035365451258819369321387139030877093305057614041991358073696204136509748027885609674966278633779244304819655990324365502166254077331188817632737087002402888648977316926448154700332944219777869568381785227331144273520771200 (-185827336711217103627/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1938756453396052078981237340273507914902692188413287290736694231438891357956991692739139403139145179399991616586526116826473442765502394431185006456785130113037916032363320410738533911394154617572275446251075940615305731060525637347889473440874763 (-938793096260235435273/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043181871856177907838030463134932148534832374534425909682795128539449787711576293218436356984733817639832020432764399829878321494826138946088359250245925022851302626578633562578275294206795414810681680024044695936115616954325577169881112019632396 (-921612184093592715813/250000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 139 21 4 :=
  .split 2 false packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 139 21 4 :=
  .split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 892191610159191905283616427803507325153449061727333294537990310965409156624024724413896987216392215756285537307822287813030302590879535568503964293577089246439975742602914423907809623387106598654971852140139218038804571347098919550419351120695563 (-375115639372017141543/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3200035190270556686338293083031168526124479308425673718948534532834965580544872831850388040917817445121405958926730748090267948368644859975494523958631249919332095642202083323019708068211949700587812098228025969147159564952427812645468268020273280 (-1842847761923351391/500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 536170222584144619042764967092302651548474100251678424651358813512378372220263694144123385180078616686171101685759459184241235877354774480516763155321451891085875732503050694434597310297938387560071820478702790389626017860041892662376201669116171 (-23390921948986444287/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3184526091966825866890965445804527792145872197503349389326512023338067963268000064885291447475231554607759644635223882503995351632480034578900749762614619561492571981441334856604081979231271661696602932369399834220122027493727578305417499260678272 (-1833916310620522143/500000000000000000:ℚ) true)))

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree11 : ClippedChartTree 139 21 4 :=
  .split 1 true packedTree9 packedTree10

private theorem packedTree11OK : packedTree11.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree9OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 139 21 4 :=
  .leaf (decodeClippedLeaf 16 1580140218423222447317272886382199894201440172462740603088220424074812120405807510596693808286991977795328270302832166738028429813607204310452124862347145247709362130480604532453670403637127911845498266683113066202917929314496725271732386801811718 (-219827189881237636857/62500000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 139 21 4 :=
  .split 2 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 139 21 4 :=
  .split 0 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 139 21 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 1157607079930737601591592138089669724422760766954016317993975742019189756230461039255683799954396082277483529426944038287718832762719716768449767038280011905039019548257691058938785449521151255517560554637832374268871539458398153006517872119099522 (-470693189592134216613/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2989803478631445227778207721586613127444936495892200650942742490327466966966703950511366118465518828283825730478013408086292261163145436144806004110857279967098989131257663610256389987153044597438438214373272026738490585888395059948016991553356051 (-117691409807999253/31250000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1857638130347146667946249388032921291598831233541288628069008150645258679431574558392125724787443343401855309881327300353174378861919019561256679797251078642507806941631423864075961112204603227974004494521242197592065996609031154493072922919207187 (-937260983600582904819/250000000000000000000:ℚ) true)))

private theorem packedTree15OK : packedTree15.check model (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 139 21 4 :=
  .split 0 true packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 1 false false)=true := by
  rw [show tree=packedTree16 from rfl]
  exact packedTree16OK

private theorem numeric310Collision36S0CompactSplitPartTeGrouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X model.core.orders model.core.signs) : False := by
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
    (chart : ChartFacts (⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![false,false,true]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,true],![false,false,true]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 1 false false).Contains X (![![0,1,2],![0,1,2],![2,1,0]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![false,false,true]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision36S0CompactSplitPartTeGrouped4Support16

#print axioms solution
