-- Prove2me | solution 1 for Hlawka310.collision_cases_Split196S2Td
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T20:07:54.55776+00:00
-- url     : https://prove2.me/submissions/4d427e18-dd14-4865-949d-02298800f457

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

private def supportWords : Array ℕ := #[479944000384936540729458790871086133766223468344066464696153095160551821338771098777535436335985447399606033015642112880406919282677283002437125693335954286516624959318994767287972359104461969484783362825845338492665091493351727004796191809080226299986301334674795147656124334767082486847413697924765114200167401581442370609256226735192679530274578880337143647969635937636479597028092202673738180627416823423097760,
  836922715355589343089302438102505321839397782176266415821513266262286334647490552948333559851972605420671844401703593660562267897178133383100255107723335080968408881582751219178706760543618636696350073750862058520602968934356584273545302435460704185043620590136957638324213418886010008359378693918012278938712711654260325199962588401386414001850695481277824211689976739498077743477080998663642478269509693512870623,
  599047197179162522927157267502134742132163497344533165954280545059713069445433814427718554738228581935688141292422228706133069677737245635647092135922584348118494541342992480797679552395670544572317388328068143640945523877453572360018494258355782058176807621583409534923275442785316185665365940482036825102689067989840428970755170015274343643024137260684132829746056568337653794772192685058653921709677186369502906,
  566429815951546846395606205582959729771714745162436438183976328532302384773104457361433400472953316159486920307776263685757833054004785927996844415594300134765630519279749903100852363159943778302695099207468168514364617002616883039638754184147359923968845253691084388655467090751043050816544988789279323861104209066803986046331877772375035267818146040391836091100864953311731797429984302377631850546504026944969275,
  572091013020274539348900841024731778384798944898735125150184677031907446186324900469317097341344332931824519687173764610882618510900080228932707033695623927421343865062977781188371023938385684223990835515538957707781324131954248147829932203019992337244309825373005348652926286315921923178760337233182647835842873217795090870451669103237235474280096684565305201414812610975403981350255582478205688488133713277579320,
  975429357869574663569770207039136562312571230524686616558952453423486686375980096652673489822390791993036650479512600062852990345145638857125370323392635056486205491785599033297592001641139086067958113005875811945945260741025744062992787176818819984795093329094990412614919334302979450919780740904550744326741943382128973886006125113647606293947599742825133583414025671715118939622516371685943274821639061002633762,
  788676331411844989865767877225850934750851922257483349631103559221654414936615461980889786030018558932322060539512047918219262197932154588233074949187288547717482849320885179832421382588365439759283627887998543944074059294209123406431612310778658907068949366939759172486462623708287076490389983594066454063334166119722179680371628665514900725190739904077194107061721565921019957538879179596048768334789529712918076,
  720855790440465604821956243122349907180802362672613597979260390163377131222663783562959409962796608067218078724094813004901993302301938106224428713912093150812587112384076775403430276726738779430845553413766842659308933326096411008408544733722128489523203176316812953626515399863302279158836633087379801291062478157770331272638432827548006192506493576145088606313296122940693204941788253658921295347306480881405383,
  3559672749749111400346362987398211758253802695169382239643124632293741329854878418252811861930311004330791254084072707830551638185516442754393116544238675034893079284192748508815477312740074226871432264091864609078355770414008897707857228617391555653205788974]

private def model : ClippedChartReplay 128 138 22 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5232295683/312500000000:ℚ),(10372710013/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2432589437599/2500000000000:ℚ),(311500615069/2500000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(784980995119/1000000000000:ℚ),(754834197493/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3151712957939/5000000000000:ℚ),(1270295542597/2500000000000:ℚ),(330829712159/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(704749042891/1000000000000:ℚ),(45851391617/100000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(640107398887/1000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(32847516221/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32847516221/2500000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 138 22 4 :=
  .split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2873307015225503602386103570567267770009715690308413269928137292698284405785777768801939880746012227786337680569825150919052185806308603450229980150141195126697382458296889136384512902713506236751614609415919894883074258537393168671376196588101762 (-58660241289921385406739/15500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082875207334679979068745516533661569735056187061781881302080590049079073161835304449765391976960512110539476538830708962838423730333044166128734612617518777151299104788688786118535190894146487165728805744773947816196437083719599804572065534926978 (-28652085349718048769777/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2270833443940461225668031275602544927375094251012018891270173812716341641721012917147350361409618909016052212241655747993150853996601584050139359594597959664988037596766712250124696255289292733103008047299306951866829449901282820464667460252663938 (-29565610783421496376683/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3234482830051029331497031681995162371075910957991211756831591337649333665778736131974332478357005704555739257191929207014852869157296015802293662683504028799356195176447988406989787946987292296659667723701512993881126536773292674827787668054491265 (-28871626613472595559049/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2862524210761183210336843338053034802547396218884284801883519733334608301384361146601760774970194241337877372406618562160887276534724246329668927900966120845210306518048598439280245808341176538764974964505880878699048270261251020819045752934424839 (-58956637704697159308891/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2230220469455780836503731666088929748666232741733704271819990748257155227504187279054152143145101998170356856660193766947078783032430500690016651897600315436154588608545493398073435006144917809957025729125584426778684587981113928245823591814193282 (-14519750199099935271363/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1976360486367895459135205521602482559010225591796779990503374461369559862059234409232258127997476903118720540860068481697102593671517154193796925573532052543239253331875536381195996390194705337474940593661142028431487554036372625560847068693565570 (-5648095618217924694393/1550000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 952235829874568183566246597879268389378937541559538448249482290987240334450865876237481580549410653870012328051795987296206348644622591848830307141575321324981089196012710471802715511739635324782249239149953217207904264319411639283923383883284610 (-29402898973539546892257/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2930983126080746879537053770611664414479551828658788285007825119195861129124098394219811914462557759075117781711211225144980206158302430642326109636597996638205645784467552655841666179200185022695919801681078354355236489795864261917572082561233026 (-29348054357955014634111/7750000000000000000000:ℚ) true)))
  (.split 0 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 960767710623026421657327343675457629250091146813806091611822136564913432026107778669674597300387436185300456998295779919584429680930510489556101093294550574690115378337534356189880703466085808887334921946655994229800520477630567497471269450559756 (-11826513376889500795311/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 714490275775649803573530960613944722234471615303833439261667793260351808009724634723944467690756707474251401097911585201875728957313173978347443390900841145350528093407414712650175664169204068430017698144288406516645486549318580088741186795757838 (-29326379702029323993621/7750000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 556414653012475269617433938975678633182052270369299175522249934908487713573842591136893566170101259145238052528675487085170039324688677455599372426897805845854498452117484593186586340446466577604217681974812412776562925765255449345372810150916364 (-58798638879134782779657/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1332568980400415555981352027068572235984633034601254158901006475927431249058134303188965018636909818970189061202995051988636893134024384017985759783244086930151984079233989606575777441850013083582344049295737983600822055494138426923192436666007820 (-5902483871810888901381/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 655016145247352557736688683213249133391196041866005740056426415152460471290078113697698628378697245960129098258201434222363401378041428491249992323469414352921193517886875714899798104671096668248834149397818464394308584844008306289712404184740110 (-29577686767247225589567/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1453933458999398651072046430665236713796792172864627341059081885706062526107844914985365966186917053013607593647483996116648527748426048156086988490536068267184263377117715975787543198702748873744279820226105594060739352362365517154724963193430278 (-14785301827320140477097/3875000000000000000000:ℚ) true))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1009169472950869909947106185229309333689203735598474718747917106429354649479576013054625302100986900161438406699937720846430648125160425530744770422529788607527621508239313523281845404179898315972213559055313229836777669936382977394411154614993026 (-58931753663383449579609/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2306209344261399114033328882368124012709336469961558691993506788519437512780704791420397628326261420010445626338775604327198235556752715516168145120385889800766664885807086178538477282991402379157945413052623405336995114421633958075918167135641730 (-29477232107000843063523/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1010047931758538713641461509789661411023683857564992000327704246772562347482777449979324113505381429441664867509771413284705900390718215387705572653132057137034728825693854582007584168416581070724892834408241835162472135841606645047945637903155328 (-381322219426643243283/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 925285434634339220484729326425861391489942716582135979975461584203915733803389546506432557851893256227194320775196442788610071318093256915927065978759079876199437149234779595057611256169278249554354578172264750398487837284976349190282506038087809 (-59115926283476334711969/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2251963588221764471397183099903327272953585086980269795872387817236424081396867291420266011247273686060755400147437680734971228787836560941320233954107638455800616213287621402980388457281121744814162410782988151920470102329184980232467497653166210 (-29071252013922997106151/7750000000000000000000:ℚ) true)))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 479715452341235773535855561882045597045739464806443680021992492400196485757428344840519495639955238119106928185248415759470371679759695539477855323364161072202998590521802307380008217546193375813830461400175832706553617211492628737295685655572610 (-29480110356667431430311/7750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2103051640574563606127888369669968683131210017170129810317249690270720799900655001295222133633946331985596132667161191851507395950365158253426254733242551501840496099631323434026512918674580396488732073564139780957266310305432947789362149520748674 (-29051113062412934231871/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 960879478005571287452098567636248451756296343489186087495926442126966469951542646872770477434436721951879030015995666619666172732040399083665581888316554671006409355780909952323499587304202528796428851435352521214838961171995968919753071850020994 (-1475856514129198418499/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2232889967358893624929439144704938853936304852429154460781747926323748373323786219125283882110343596764246960905158375630244825629750526833145526111229870136014529546534975794241647517446642619700803963500547162251332011192111076628457578970939522 (-14322692972693558055123/3875000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2341809352379916944897025757465179674815250313375823517284389045149971480147782987897524576809455585315971743028650842354038194820236672099898128057690974212425013680643732161443390657421903647252182862274092308762609296046026551820166480261980290 (-59012637826847909654007/15500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2035814326336648744221582073522146863186896479046820526203653044327944061615492022964540069729954165403243440469437115824285781137643166558847749989555571356808141532620848626688109355769014641875017215418058302462304639522491867291404464707621132 (-29512142786636403799383/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 998991660561676875477540869165300134118826867566791148261008826132416473184380709909619668233599777981847316653946161977978298856477852486088134360067700033211297053592333382625131843005940195751543396437509383856353019438113885498046618752618766 (-7388045459389287745299/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2214635392253218250756419669359068250641925714343034343551561091424684482332291529921973911104380792033525219722195147900156149318307265543095771901765185676023017254796216403388414877699207130612137096635183539155186402468131536799466474428715267 (-29283018942521350500387/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 532977025078736863810158154444134737516523837258018360213552216943288493901480459166312721081056190283381850137323395442033385260663868819248592236605974745344037693174771149097820414125381520156871352815169148606264764793816490984067959324913794 (-14704827819770989284099/3875000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 735321673802593768001271808181311948403816987461747065304136025468635889641467997456755518012807014917753901234510084774771503053263026067756544157815444357703297707089275491762174340209903830240773133888499023967008688707926209902256640076783745 (-294447612714170203539/77500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 325957915908910080457944178297741774650077087992088498785092849432479696196610907391187249921521383231291639785346641581937729536827263519777929858294331163896705971118218376691845884058240605972873745834295782626385297251473842078508614312022280 (-58791152872244231229129/15500000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤138) (j : Fin n) :
    Fin 138 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough138 : ∀ j : Fin 10,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h138 : j.val<138
  · let offset : Fin 10 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough138 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 2873307015225503602386103570567267770009715690308413269928137292698284405785777768801939880746012227786337680569825150919052185806308603450229980150141195126697382458296889136384512902713506236751614609415919894883074258537393168671376196588101762 (-58660241289921385406739/15500000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 138 22 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3082875207334679979068745516533661569735056187061781881302080590049079073161835304449765391976960512110539476538830708962838423730333044166128734612617518777151299104788688786118535190894146487165728805744773947816196437083719599804572065534926978 (-28652085349718048769777/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2270833443940461225668031275602544927375094251012018891270173812716341641721012917147350361409618909016052212241655747993150853996601584050139359594597959664988037596766712250124696255289292733103008047299306951866829449901282820464667460252663938 (-29565610783421496376683/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3234482830051029331497031681995162371075910957991211756831591337649333665778736131974332478357005704555739257191929207014852869157296015802293662683504028799356195176447988406989787946987292296659667723701512993881126536773292674827787668054491265 (-28871626613472595559049/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2862524210761183210336843338053034802547396218884284801883519733334608301384361146601760774970194241337877372406618562160887276534724246329668927900966120845210306518048598439280245808341176538764974964505880878699048270261251020819045752934424839 (-58956637704697159308891/15500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 138 22 4 :=
  .split 0 false packedTree0 packedTree1

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree1OK⟩

private def packedTree3 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 2230220469455780836503731666088929748666232741733704271819990748257155227504187279054152143145101998170356856660193766947078783032430500690016651897600315436154588608545493398073435006144917809957025729125584426778684587981113928245823591814193282 (-14519750199099935271363/3875000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 138 22 4 :=
  .split 2 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 1976360486367895459135205521602482559010225591796779990503374461369559862059234409232258127997476903118720540860068481697102593671517154193796925573532052543239253331875536381195996390194705337474940593661142028431487554036372625560847068693565570 (-5648095618217924694393/1550000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 138 22 4 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 138 22 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 952235829874568183566246597879268389378937541559538448249482290987240334450865876237481580549410653870012328051795987296206348644622591848830307141575321324981089196012710471802715511739635324782249239149953217207904264319411639283923383883284610 (-29402898973539546892257/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2930983126080746879537053770611664414479551828658788285007825119195861129124098394219811914462557759075117781711211225144980206158302430642326109636597996638205645784467552655841666179200185022695919801681078354355236489795864261917572082561233026 (-29348054357955014634111/7750000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 138 22 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 960767710623026421657327343675457629250091146813806091611822136564913432026107778669674597300387436185300456998295779919584429680930510489556101093294550574690115378337534356189880703466085808887334921946655994229800520477630567497471269450559756 (-11826513376889500795311/3100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 714490275775649803573530960613944722234471615303833439261667793260351808009724634723944467690756707474251401097911585201875728957313173978347443390900841145350528093407414712650175664169204068430017698144288406516645486549318580088741186795757838 (-29326379702029323993621/7750000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 138 22 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 556414653012475269617433938975678633182052270369299175522249934908487713573842591136893566170101259145238052528675487085170039324688677455599372426897805845854498452117484593186586340446466577604217681974812412776562925765255449345372810150916364 (-58798638879134782779657/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1332568980400415555981352027068572235984633034601254158901006475927431249058134303188965018636909818970189061202995051988636893134024384017985759783244086930151984079233989606575777441850013083582344049295737983600822055494138426923192436666007820 (-5902483871810888901381/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 655016145247352557736688683213249133391196041866005740056426415152460471290078113697698628378697245960129098258201434222363401378041428491249992323469414352921193517886875714899798104671096668248834149397818464394308584844008306289712404184740110 (-29577686767247225589567/7750000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 138 22 4 :=
  .split 1 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 1453933458999398651072046430665236713796792172864627341059081885706062526107844914985365966186917053013607593647483996116648527748426048156086988490536068267184263377117715975787543198702748873744279820226105594060739352362365517154724963193430278 (-14785301827320140477097/3875000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 138 22 4 :=
  .split 0 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 138 22 4 :=
  .split 0 false packedTree7 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 1009169472950869909947106185229309333689203735598474718747917106429354649479576013054625302100986900161438406699937720846430648125160425530744770422529788607527621508239313523281845404179898315972213559055313229836777669936382977394411154614993026 (-58931753663383449579609/15500000000000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 138 22 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2306209344261399114033328882368124012709336469961558691993506788519437512780704791420397628326261420010445626338775604327198235556752715516168145120385889800766664885807086178538477282991402379157945413052623405336995114421633958075918167135641730 (-29477232107000843063523/7750000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1010047931758538713641461509789661411023683857564992000327704246772562347482777449979324113505381429441664867509771413284705900390718215387705572653132057137034728825693854582007584168416581070724892834408241835162472135841606645047945637903155328 (-381322219426643243283/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 925285434634339220484729326425861391489942716582135979975461584203915733803389546506432557851893256227194320775196442788610071318093256915927065978759079876199437149234779595057611256169278249554354578172264750398487837284976349190282506038087809 (-59115926283476334711969/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2251963588221764471397183099903327272953585086980269795872387817236424081396867291420266011247273686060755400147437680734971228787836560941320233954107638455800616213287621402980388457281121744814162410782988151920470102329184980232467497653166210 (-29071252013922997106151/7750000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 138 22 4 :=
  .split 0 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 138 22 4 :=
  .split 2 false packedTree13 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 138 22 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 479715452341235773535855561882045597045739464806443680021992492400196485757428344840519495639955238119106928185248415759470371679759695539477855323364161072202998590521802307380008217546193375813830461400175832706553617211492628737295685655572610 (-29480110356667431430311/7750000000000000000000:ℚ) true))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2103051640574563606127888369669968683131210017170129810317249690270720799900655001295222133633946331985596132667161191851507395950365158253426254733242551501840496099631323434026512918674580396488732073564139780957266310305432947789362149520748674 (-29051113062412934231871/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 960879478005571287452098567636248451756296343489186087495926442126966469951542646872770477434436721951879030015995666619666172732040399083665581888316554671006409355780909952323499587304202528796428851435352521214838961171995968919753071850020994 (-1475856514129198418499/387500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2232889967358893624929439144704938853936304852429154460781747926323748373323786219125283882110343596764246960905158375630244825629750526833145526111229870136014529546534975794241647517446642619700803963500547162251332011192111076628457578970939522 (-14322692972693558055123/3875000000000000000000:ℚ) true)))

private theorem packedTree18OK : packedTree18.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def packedTree19 : ClippedChartTree 138 22 4 :=
  .split 2 true packedTree17 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree17OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 2341809352379916944897025757465179674815250313375823517284389045149971480147782987897524576809455585315971743028650842354038194820236672099898128057690974212425013680643732161443390657421903647252182862274092308762609296046026551820166480261980290 (-59012637826847909654007/15500000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 138 22 4 :=
  .split 2 true
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2035814326336648744221582073522146863186896479046820526203653044327944061615492022964540069729954165403243440469437115824285781137643166558847749989555571356808141532620848626688109355769014641875017215418058302462304639522491867291404464707621132 (-29512142786636403799383/7750000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 998991660561676875477540869165300134118826867566791148261008826132416473184380709909619668233599777981847316653946161977978298856477852486088134360067700033211297053592333382625131843005940195751543396437509383856353019438113885498046618752618766 (-7388045459389287745299/1937500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2214635392253218250756419669359068250641925714343034343551561091424684482332291529921973911104380792033525219722195147900156149318307265543095771901765185676023017254796216403388414877699207130612137096635183539155186402468131536799466474428715267 (-29283018942521350500387/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 532977025078736863810158154444134737516523837258018360213552216943288493901480459166312721081056190283381850137323395442033385260663868819248592236605974745344037693174771149097820414125381520156871352815169148606264764793816490984067959324913794 (-14704827819770989284099/3875000000000000000000:ℚ) true))

private theorem packedTree21OK : packedTree21.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree22 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 735321673802593768001271808181311948403816987461747065304136025468635889641467997456755518012807014917753901234510084774771503053263026067756544157815444357703297707089275491762174340209903830240773133888499023967008688707926209902256640076783745 (-294447612714170203539/77500000000000000000:ℚ) true)

private theorem packedTree22OK : packedTree22.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true).bisect 0 true true)=true := by
  decide +kernel

private def packedTree23 : ClippedChartTree 138 22 4 :=
  .split 0 true packedTree21 packedTree22

private theorem packedTree23OK : packedTree23.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree21OK,packedTree22OK⟩

private def packedTree24 : ClippedChartTree 138 22 4 :=
  .split 0 false packedTree20 packedTree23

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree20OK,packedTree23OK⟩

private def packedTree25 : ClippedChartTree 138 22 4 :=
  .leaf (decodeClippedLeaf 16 325957915908910080457944178297741774650077087992088498785092849432479696196610907391187249921521383231291639785346641581937729536827263519777929858294331163896705971118218376691845884058240605972873745834295782626385297251473842078508614312022280 (-58791152872244231229129/15500000000000000000000:ℚ) true)

private theorem packedTree25OK : packedTree25.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 138 22 4 :=
  .split 2 false packedTree24 packedTree25

private theorem packedTree26OK : packedTree26.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree25OK⟩

private def packedTree27 : ClippedChartTree 138 22 4 :=
  .split 1 true packedTree19 packedTree26

private theorem packedTree27OK : packedTree27.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 138 22 4 :=
  .split 1 false packedTree6 packedTree27

private theorem packedTree28OK : packedTree28.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree27OK⟩

private theorem tree_checked : tree.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  rw [show tree=packedTree28 from rfl]
  exact packedTree28OK

private theorem numeric310Collision196S2CompactSplitPartTdGrouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 true true).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(25/8 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (25/8:ℚ) (63/20:ℚ) (63/43:ℚ) supportGrid310SharedP63D20N128 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP63D20N128,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked


end HlawkaSchatten.MiddlePrimal
end


open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal HlawkaSchatten.LinearCertificate

theorem solution :
  (∀ (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts (⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩ : ChartParameters) p X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool))
    (mainPos : ∀ i,0<signedPair X (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool) i ((![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) i 0))
    (bank : ∀ j,((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).eval (chartPoint p X)≤((![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 4 → HlawkaSchatten.LinearCertificate.Row 16) j).bound)
    (ranges : ((tailRatioRanges (1:ℚ)).bisect 0 true true).Contains X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision196S2CompactSplitPartTdGrouped4Support16

#print axioms solution
