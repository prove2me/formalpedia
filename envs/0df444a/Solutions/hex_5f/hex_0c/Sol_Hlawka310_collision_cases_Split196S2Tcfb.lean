-- Prove2me | solution 1 for Hlawka310.collision_cases_Split196S2Tcfb
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-02T20:06:05.721758+00:00
-- url     : https://prove2.me/submissions/edec7696-aaca-41ff-9d3f-7c49e59d64a6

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

private def supportWords : Array ℕ := #[531788379429181193087139056007835835110103096290001710071980678622177196125371260348696858408909025812765606445188926572002643745348653237850318258081222442739595167983567044322527721258776643432215797436736865608986637574128891403426485907060609600571520312594646710448891152999554649186859566404520467755275899578747765361600443213611765145134553335605782836230751674452877473457552409649105605311662762667942972,
  545564413033008574531413455960835663751711947836488657021654704132829285541405786456770182157536929807006299980756314165336343268084562201598500395235754887306759018614338126168363866895809426072391822072509867788366819467611290709312583327630687182401931401068123076854467513022614786374633912771512477946666680278623880000669265064241919671628273825561578402038224451469897572066099095852733307201075924836244648,
  705927476044948283764684866702929477857295981462632167660906821178292347168352971356120284344363481052969115867405331651663490472232564528714283793650391383579763223315642842451776335344469063378152679556779078527706098482969800809505233288144294240753038658324766981932045440257946521488012624245821185549029503558497115155187338147097514781879041037568437778856012354334746797036332481199865557529793258646659587,
  1057701415553592628159355902350779851263909705064265147720100354974491032493552811858067152655176288843578978263018078188287282074559822338580073887084010723904982211419297078101233765474535190970665109857930771240572227232797297540957414897129670224988650770776739547100860823418347692709867897008083540858284335278638672373035238712837179972607098544612192479768093152694869616785177967681313303460801461588600925,
  651732575028499370614614944595457990112434752395827307002075703308837086327016527249202659915236383715902760641941006083357261589594166739318767614976318716469287784458323515217858087277056905988775645279650200709041287449512112658528160624417416786488138057879578087363832831902152702289480767103116803930772443411178912772015226303734407619449730084718818528100453323924559043169528414549745801608041933706226209,
  636835121634683802473318738599858208899436814648917440694521311634048210621467937397251209953066156465496560359918666442610703376426071488434977471486782944560425536442188343850372270204563743999550007911637229552221024786001332739971089487762801089434384710856752086784872729733748728231768751068699432301277828297218670634483406420792328237825637595154004648591605072334253268416356410976763291239608179553341916,
  865896271820587125617767843066835773062015631150309987301313732875486397863573280807802851972123484580267976074136065089507554700778898030162414430700741201807608959192916148009827648074473418659752935447000135488732309068322123591161861992660622212668043472292750209827811856929162465248511249884855452203485696377995666535957360976109155610607439890222639186577249464612266890993854670722092353001940570525457301,
  699471270692422061497560782699540288225785557789667305985064941592890615098188137677636377153835655760479465546496063197069198428787718180009243980958845957478950313304175948803174494926611282461970788387783784773900653951415345320730587388887510552479305804711642899934850822938241926353586180792063044805635377052721610898854466447558530468051112951866590964672849627379890224826270148795309510733392358474946190,
  461423805641678808798767183289996487399666025302025466517798585400427415974670582080308482748006603073059503277153300274121483209676543935179763963630418657161598874901630492877456786845372090082789159342004003521424626233127249934718121948959518446700146190521341818640184143238175775227531144516232973111301065269351050616813243725706405279773457604011535014680309022321657649732826183050362773156527739678578274,
  957685813919330331946471738277922646157593517310217266750281193907595219332762796822572262211932896915507201456952011632895800321213189194725765190341257597118340780787115168613326483217546803595555620265577158153587211016564307423192996062476309963729635818176421751299688073068047002918671281158672497047879270806035194595582751703739198976948391821547907254212447648264631619618976482706659367652679648787211224,
  648164292586319620793289234290490267918021031992895792252404366333081537938519139376406346964941662521208892212059657458099781107209497987033727384789148273905132664551763686396591278364585565237545060009930693388630951189759477557460767042708840736756421976194750056620625785346159039006616107312628298319927455949351346972851899649227111142372328293638341484756113096951192823099315983945425771171384194368482611,
  45977172621221156662711570]

private def model : ClippedChartReplay 128 177 24 4 where
  core := ⟨⟨(3522239/3100000:ℚ),(36981639/15500000:ℚ),(877/1250:ℚ),(2483305489017/10000000000000:ℚ),(432366728627/2500000000000:ℚ)⟩,![![0,1,2],![0,2,1],![1,0,2]],![![true,true,true],![true,true,true],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP63D20N128 (by decide) (63/43:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(175360311691/200000000000:ℚ),(99438365127/312500000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(353358980533/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7196402830633/10000000000000:ℚ),(330431416149/625000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8890033755119/10000000000000:ℚ),(754834197493/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8248840317793/10000000000000:ℚ),(529308146403/1250000000000:ℚ),(13092257399/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(283095044707/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4255351899781/5000000000000:ℚ),(99438365127/312500000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4336697346827/5000000000000:ℚ),(754834197493/2500000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1394544058469/2000000000000:ℚ),(330431416149/625000000000:ℚ),(124933526543/1250000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(361493545117/500000000000:ℚ),(1270295542597/2500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4375502123203/5000000000000:ℚ),(100147170883/312500000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(38898437669/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7168228923341/10000000000000:ℚ),(1328769141419/2500000000000:ℚ),(33227991621/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(3992242527991/5000000000000:ℚ),(529308146403/1250000000000:ℚ),(290539776609/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8223412472051/10000000000000:ℚ),(2129946508483/5000000000000:ℚ),(164719107139/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8433046008837/10000000000000:ℚ),(202512974009/500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7402123318629/10000000000000:ℚ),(1270295542597/2500000000000:ℚ),(44924289177/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(758237011043/1000000000000:ℚ),(202512974009/500000000000:ℚ),(268824336073/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2065198398137/2500000000000:ℚ),(202512974009/500000000000:ℚ),(198436931087/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5758846055917/10000000000000:ℚ),(45851391617/100000000000:ℚ),(967196796477/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2670699298703/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7152821986099/10000000000000:ℚ),(202512974009/500000000000:ℚ),(1504845468623/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(32847516221/2500000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩],![⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(2034868985073/5000000000000:ℚ),(2034868985073/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(573127527003/5000000000000:ℚ),(573127527003/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 177 24 4 :=
  .split 2 true
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1852387928529989235652264094035267568903486365711922825879950026531080735903385397036306388792214531017575422543908742232919394707943524425290480247744204132767329556153708260708472401258835644675189511823552332423470597893784309109777773888536832 (-14744651771035068935391/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1165120134958328468750509541376049599119487496402693471568218931839012268700597789389386755344498559369702957997086895244949111078009626924336241123902381630295433287158275215927414602190748428404651448688636969430856972253013681048008784152695043 (-58783660720067515615887/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2747127813455078553524798658294154703489951069754482721103757139625770248549391257941761610745732050736342721223692589156900067570065114477369190670078910732041959790153605203864819559919989060920479063272456602519543379039075030501208914797289603 (-59158347632722514313723/15500000000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1055371467736078393417269076474363366343100701202439139581151008534327337312877951415274354511594159102308634002235924698271019555545403343851315622780742304048545958481435446493640322462964436121484145665372156327188098820375174739223044706742535 (-5888398416429749342697/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631619805048016919695709126495232336237275220417719706236879991820290989371545775813359320985608791421140785552512226078792188556218624003566743641492086306115950506959257007741429303823526183525823519084511011044704469883495920351009059634839816 (-58521331469233247580039/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1217598320187691068188664657770233099971134149763198084868476756181132946998108271977223631136503392674427963549218624352162244698659196111628841844413020409187779243933962817223451566738734346123919362874755774881942121031674646610122633162883337 (-58856590973866247031393/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1015530315922003858009458272569181152627310358819527816820626852977347514384932456725514560482189731970160634583471972702144358290698892949508655333643365036197494603904662549569069798832730565131588496352590166506076851762338565229259030469337351 (-14732909876050386749769/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2413209435096870981265712940831045759736505393679148244160406968611898645757377813571215784102481327273357450811611769348923294982246867324774320552597792438731738849953856107179014385853527662802522512264297180591102815094656549189463206735515912 (-29391548489336060179773/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1031652246427206581925600526089524938486147386958648209052900025196932189769060999926692540517811683173444233461626146661164834176042179291397455455664263643983308451973341072683165428233035025393888372892314549301980254841277146502815434430202121 (-58815948342241102278093/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1408654801884624667049725397595523424792519471639579719202484669067445804094329602460929292549309623083947260180303860841688796935021123439820976398134478296634589071005680233548054222334718057838810319863999268600432022608871863316160152007770378 (-59059359979311334584279/15500000000000000000000:ℚ) true))))))
  (.split 0 false
  (.split 1 true
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1374619771544116863229396948467040772628823773601351547349882095898056825594049532487881937779789543298962586238198208302939112797105332799029040967202993889001869482294978389551290361293645548307025284695909673180877341264093580554772054907822347 (-59132454451290398306577/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1107434855583239296062840942760267315303972343845502131729054899003649268684859986591520398511196702340962703307081970990277238100693267983335979373923867883510303631865163973841241892994348382481788237560311272469807401102666567420805535487312135 (-7329659389663379524143/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1982337944556070531991233665747513345665495062874963681925175173784864422570430852757034593461914523248333476331611744989629725484129416127598785325751139480327919026634748032049504669741803768481947888609048607700604587271292929669846945178149127 (-29423976067676243689779/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1475543712368421146766476833934934349992574077031081024255739457555070635126618073097815759108957238640613049821445287817882385194004851331950173181781622304794207122318984411716725534830638288335977916321030971845576194263675958896143051540332801 (-29564266833417508095399/7750000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1799266722705687067861073683123730219945155307165232992258309734838818130443383670082416907244807121846018834001711005514652749256536888722938181820129985436147887954924383616808440952670244068994397068804960894063421848447433908215714150914330755 (-1838294161292024775189/484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1389420210985835445589684611609311345084032764516687929338987296087739529678204335414058858611923388917974404965188248251172020057254658419603432092561903690009036339590624119471210782152438128207333905261880048591133517247043098758053178744107272 (-1183332745654531045731/310000000000000000000:ℚ) true))))
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 861353163425171268595560053642122254069476641441635131214425033696019319680821997598423239591376251717208683792907934019770883324682060540021862548662622624364452290138206896560104473807464460652332584922586154695083767824900615191741771290837254 (-920142423543105149907/242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1234176306414399499434273036286383616143212871910210339577736957489413531059693913583999727692284813577007473783830069698172202414156067843359025755929076517318298317976366352478593261433265566243753869679520876528565296362744254189414074103468294 (-29549988639882253426761/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 276972415801945010236969468658510543094441637426256701395527876864380674177080971765334494731287309295496893710193397233586774820816091324822459585846284704184983300096853643150781376028148928401359392945533363039919765200898374188301905621012742 (-58433617187125477807221/15500000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 2071687827234640188169084869253742091317170831599157371953102366402773035248252481659794204211838344159437343379133639931440914245314542243304264691778377206304891828448522499143016526290309190131894486575446235080345564563397556578671523757731969 (-29537332198030276984077/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2397124152624117121754487606330679809871994929313308131784424175583995027043826673148276633245221255435190531528746654133755693928871060067686096645900509571317442584236554489583902518895265894695451499348733962304791579816140021882787526995488896 (-59103673175810643685071/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1135906287428244322943647799240608918065305293177100020510816848146540791796252518946630766613066039197917308445673689877646822508057414729534421355879760477958562498691384304315763053040712189307857327026689856130676517882024708410594202940366977 (-59109834861912029494503/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2358722797035847865471195680843512802940311367062000454273476196180890543991523293617790820920584335010354261970953833049987534929794926683419115928987309314011610294105063420608237057139248925655839709662396385814600550135535790130500438996832532 (-29286912332276333328969/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1742366706217795989633055804572038891817438529527562943699944670498449271748195843832787458852659302954056443264163404314260640310424046476719403888840212248509469369601523888983188879054194285028731148336205202810344630639342430228440857855938832 (-1180139130598036464249/310000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2030735122623990926205577108881332382707172371291097377229301455947740285799651262913238466803206605657090362691154493616055811088470181589408737521971678329230696847073190857156722964676005218478718149081593632668387796190901694825210988171788545 (-7374383412046972664697/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3007804591047877363911345554384346419721174264757205622188438368768705984046054250232228107836971841592854604312844095780181316378200814351463807696312624305692756340291609125887166575582251166326640828897960047317937283636228077964584786675532036 (-5875460217114915047433/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1673184363426127494912322153162346136667268327933416361682029807370744205563429627035599507289016849210640245904929932962279640083417020594035027643594248973420268738086744395673476929152958916796985019149117827213366003829679010340300853733032198 (-59128627150739681875221/15500000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1127896699747786279991493603299091481967351447355245169026046429756459479529840220555610705535543120486413830708122200729701615942247443278104353090738564118039291916362074830837275836155088369269447481063883613067359276051817003821558275654086913 (-59100911616968537583987/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1827004620869212224607789370740037120014645979139997550514403536358156150165347254763874194125034670348521782716708022814228286793896914609166500863911628214193502133245134668156068684649610043024061682107823526007178681074378532008725367259398411 (-58930473561317213092053/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2015392907009601079304471403637370269616859024260273114178322645044674408352225177269311780488642943465612224845659901199144231302742193671626810593568375489266051121402128965827308903738077694578896721487783553924531620078011809516096264384249987 (-11821557128736827141403/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2245269136153535444618551809656654075937009221104617416491738082943396668504713419746209360428176219309226220041506906478378282798966828666535479770726116658081928255518308712230533888626255319670250600353154017227955929459589669575248870275682561 (-29354885492320912937097/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 813620885374548112174276734309205139834229637976756466975936621015270270698903643203151484562218891747121359123840751315712182986317465486328213080300372819140887442707040558683029841316670908797434710961418763358680112394155858888817498910384258 (-59003544341191127338821/15500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1166591135407925437477228520686389435305495417530767531881079171502731871318917823101913176409440769195023033843076449829163713805494002524824684075231036495520258214234961859201698876924668364442636779513993430806106591638897152588637579766157584 (-11825252494565967171999/3100000000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (25/8:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤177) (j : Fin n) :
    Fin 177 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
  decide +kernel

private theorem supportThrough177 : ∀ j : Fin 49,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP63D20N128 (63/43:ℚ) := by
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
  by_cases h177 : j.val<177
  · let offset : Fin 49 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough177 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 177 24 4 :=
  .split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1852387928529989235652264094035267568903486365711922825879950026531080735903385397036306388792214531017575422543908742232919394707943524425290480247744204132767329556153708260708472401258835644675189511823552332423470597893784309109777773888536832 (-14744651771035068935391/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1165120134958328468750509541376049599119487496402693471568218931839012268700597789389386755344498559369702957997086895244949111078009626924336241123902381630295433287158275215927414602190748428404651448688636969430856972253013681048008784152695043 (-58783660720067515615887/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2747127813455078553524798658294154703489951069754482721103757139625770248549391257941761610745732050736342721223692589156900067570065114477369190670078910732041959790153605203864819559919989060920479063272456602519543379039075030501208914797289603 (-59158347632722514313723/15500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 177 24 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1055371467736078393417269076474363366343100701202439139581151008534327337312877951415274354511594159102308634002235924698271019555545403343851315622780742304048545958481435446493640322462964436121484145665372156327188098820375174739223044706742535 (-5888398416429749342697/1550000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2631619805048016919695709126495232336237275220417719706236879991820290989371545775813359320985608791421140785552512226078792188556218624003566743641492086306115950506959257007741429303823526183525823519084511011044704469883495920351009059634839816 (-58521331469233247580039/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1217598320187691068188664657770233099971134149763198084868476756181132946998108271977223631136503392674427963549218624352162244698659196111628841844413020409187779243933962817223451566738734346123919362874755774881942121031674646610122633162883337 (-58856590973866247031393/15500000000000000000000:ℚ) true))

private theorem packedTree1OK : packedTree1.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 177 24 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1015530315922003858009458272569181152627310358819527816820626852977347514384932456725514560482189731970160634583471972702144358290698892949508655333643365036197494603904662549569069798832730565131588496352590166506076851762338565229259030469337351 (-14732909876050386749769/3875000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2413209435096870981265712940831045759736505393679148244160406968611898645757377813571215784102481327273357450811611769348923294982246867324774320552597792438731738849953856107179014385853527662802522512264297180591102815094656549189463206735515912 (-29391548489336060179773/7750000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1031652246427206581925600526089524938486147386958648209052900025196932189769060999926692540517811683173444233461626146661164834176042179291397455455664263643983308451973341072683165428233035025393888372892314549301980254841277146502815434430202121 (-58815948342241102278093/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1408654801884624667049725397595523424792519471639579719202484669067445804094329602460929292549309623083947260180303860841688796935021123439820976398134478296634589071005680233548054222334718057838810319863999268600432022608871863316160152007770378 (-59059359979311334584279/15500000000000000000000:ℚ) true)))

private theorem packedTree2OK : packedTree2.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 177 24 4 :=
  .split 1 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 177 24 4 :=
  .split 0 true packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 177 24 4 :=
  .split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1374619771544116863229396948467040772628823773601351547349882095898056825594049532487881937779789543298962586238198208302939112797105332799029040967202993889001869482294978389551290361293645548307025284695909673180877341264093580554772054907822347 (-59132454451290398306577/15500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1107434855583239296062840942760267315303972343845502131729054899003649268684859986591520398511196702340962703307081970990277238100693267983335979373923867883510303631865163973841241892994348382481788237560311272469807401102666567420805535487312135 (-7329659389663379524143/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1982337944556070531991233665747513345665495062874963681925175173784864422570430852757034593461914523248333476331611744989629725484129416127598785325751139480327919026634748032049504669741803768481947888609048607700604587271292929669846945178149127 (-29423976067676243689779/7750000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1475543712368421146766476833934934349992574077031081024255739457555070635126618073097815759108957238640613049821445287817882385194004851331950173181781622304794207122318984411716725534830638288335977916321030971845576194263675958896143051540332801 (-29564266833417508095399/7750000000000000000000:ℚ) true))

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 177 24 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1799266722705687067861073683123730219945155307165232992258309734838818130443383670082416907244807121846018834001711005514652749256536888722938181820129985436147887954924383616808440952670244068994397068804960894063421848447433908215714150914330755 (-1838294161292024775189/484375000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1389420210985835445589684611609311345084032764516687929338987296087739529678204335414058858611923388917974404965188248251172020057254658419603432092561903690009036339590624119471210782152438128207333905261880048591133517247043098758053178744107272 (-1183332745654531045731/310000000000000000000:ℚ) true))

private theorem packedTree6OK : packedTree6.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 1 true true)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 177 24 4 :=
  .split 1 true packedTree5 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 177 24 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 861353163425171268595560053642122254069476641441635131214425033696019319680821997598423239591376251717208683792907934019770883324682060540021862548662622624364452290138206896560104473807464460652332584922586154695083767824900615191741771290837254 (-920142423543105149907/242187500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1234176306414399499434273036286383616143212871910210339577736957489413531059693913583999727692284813577007473783830069698172202414156067843359025755929076517318298317976366352478593261433265566243753869679520876528565296362744254189414074103468294 (-29549988639882253426761/7750000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 276972415801945010236969468658510543094441637426256701395527876864380674177080971765334494731287309295496893710193397233586774820816091324822459585846284704184983300096853643150781376028148928401359392945533363039919765200898374188301905621012742 (-58433617187125477807221/15500000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 177 24 4 :=
  .split 0 false packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 177 24 4 :=
  .split 2 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 177 24 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 2071687827234640188169084869253742091317170831599157371953102366402773035248252481659794204211838344159437343379133639931440914245314542243304264691778377206304891828448522499143016526290309190131894486575446235080345564563397556578671523757731969 (-29537332198030276984077/7750000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2397124152624117121754487606330679809871994929313308131784424175583995027043826673148276633245221255435190531528746654133755693928871060067686096645900509571317442584236554489583902518895265894695451499348733962304791579816140021882787526995488896 (-59103673175810643685071/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1135906287428244322943647799240608918065305293177100020510816848146540791796252518946630766613066039197917308445673689877646822508057414729534421355879760477958562498691384304315763053040712189307857327026689856130676517882024708410594202940366977 (-59109834861912029494503/15500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2358722797035847865471195680843512802940311367062000454273476196180890543991523293617790820920584335010354261970953833049987534929794926683419115928987309314011610294105063420608237057139248925655839709662396385814600550135535790130500438996832532 (-29286912332276333328969/7750000000000000000000:ℚ) true)))

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 177 24 4 :=
  .leaf (decodeClippedLeaf 16 1742366706217795989633055804572038891817438529527562943699944670498449271748195843832787458852659302954056443264163404314260640310424046476719403888840212248509469369601523888983188879054194285028731148336205202810344630639342430228440857855938832 (-1180139130598036464249/310000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 177 24 4 :=
  .split 2 false packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 177 24 4 :=
  .split 1 true packedTree10 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 177 24 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2030735122623990926205577108881332382707172371291097377229301455947740285799651262913238466803206605657090362691154493616055811088470181589408737521971678329230696847073190857156722964676005218478718149081593632668387796190901694825210988171788545 (-7374383412046972664697/1937500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3007804591047877363911345554384346419721174264757205622188438368768705984046054250232228107836971841592854604312844095780181316378200814351463807696312624305692756340291609125887166575582251166326640828897960047317937283636228077964584786675532036 (-5875460217114915047433/1550000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1673184363426127494912322153162346136667268327933416361682029807370744205563429627035599507289016849210640245904929932962279640083417020594035027643594248973420268738086744395673476929152958916796985019149117827213366003829679010340300853733032198 (-59128627150739681875221/15500000000000000000000:ℚ) true))

private theorem packedTree15OK : packedTree15.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 177 24 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1127896699747786279991493603299091481967351447355245169026046429756459479529840220555610705535543120486413830708122200729701615942247443278104353090738564118039291916362074830837275836155088369269447481063883613067359276051817003821558275654086913 (-59100911616968537583987/15500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1827004620869212224607789370740037120014645979139997550514403536358156150165347254763874194125034670348521782716708022814228286793896914609166500863911628214193502133245134668156068684649610043024061682107823526007178681074378532008725367259398411 (-58930473561317213092053/15500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2015392907009601079304471403637370269616859024260273114178322645044674408352225177269311780488642943465612224845659901199144231302742193671626810593568375489266051121402128965827308903738077694578896721487783553924531620078011809516096264384249987 (-11821557128736827141403/3100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2245269136153535444618551809656654075937009221104617416491738082943396668504713419746209360428176219309226220041506906478378282798966828666535479770726116658081928255518308712230533888626255319670250600353154017227955929459589669575248870275682561 (-29354885492320912937097/7750000000000000000000:ℚ) true)))

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 177 24 4 :=
  .leaf (decodeClippedLeaf 16 813620885374548112174276734309205139834229637976756466975936621015270270698903643203151484562218891747121359123840751315712182986317465486328213080300372819140887442707040558683029841316670908797434710961418763358680112394155858888817498910384258 (-59003544341191127338821/15500000000000000000000:ℚ) true)

private theorem packedTree17OK : packedTree17.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true).bisect 0 false true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 177 24 4 :=
  .split 0 false packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 177 24 4 :=
  .split 2 false packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 177 24 4 :=
  .leaf (decodeClippedLeaf 16 1166591135407925437477228520686389435305495417530767531881079171502731871318917823101913176409440769195023033843076449829163713805494002524824684075231036495520258214234961859201698876924668364442636779513993430806106591638897152588637579766157584 (-11825252494565967171999/3100000000000000000000:ℚ) true)

private theorem packedTree20OK : packedTree20.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 177 24 4 :=
  .split 1 true packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 177 24 4 :=
  .split 2 true packedTree14 packedTree21

private theorem packedTree22OK : packedTree22.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree21OK⟩

private theorem tree_checked : tree.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true)=true := by
  rw [show tree=packedTree22 from rfl]
  exact packedTree22OK

private theorem numeric310Collision196S2CompactSplitPartTcfbGrouped4Support16 (p : ℝ) (hL : (25/8 : ℝ)≤p) (hU : p≤(63/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).Contains X model.core.orders model.core.signs) : False := by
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
    (ranges : ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).Contains X (![![0,1,2],![0,2,1],![1,0,2]] : Fin 3 → Fin 3 → Fin 3) (![![true,true,true],![true,true,true],![true,true,false]] : Fin 3 → Fin 3 → Bool)),
False) :=
  @HlawkaSchatten.MiddlePrimal.numeric310Collision196S2CompactSplitPartTcfbGrouped4Support16

#print axioms solution
