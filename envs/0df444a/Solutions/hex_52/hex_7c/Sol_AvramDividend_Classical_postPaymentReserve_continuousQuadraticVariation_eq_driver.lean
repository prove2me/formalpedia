-- Prove2me | solution 1 for AvramDividend.Classical.postPaymentReserve_continuousQuadraticVariation_eq_driver
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:23.149897+00:00
-- url     : https://prove2.me/submissions/61ebab27-2a03-4af0-8153-6aafe7f4805e

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_68.hex_da.Def_StochLean_Probability_Process_Semimartingale_QuadraticCovariation_ContinuousPart_F000
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_1e.hex_0b.Thm_AvramDividend_Classical_continuousQuadraticVariation_add_finiteVariation_stochlean
import Definitions.hex_8e.hex_cd.Def_SourceProof_63e1469ea21d6ee826860dba
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D)
    (hF : F.rightCont.IsUsual P)
    (hX : IsSemimartingale X.X F.rightCont P)
    (hU : IsSemimartingale (fun t ω => x + X.X t ω - rightLimit D t ω)
      F.rightCont P) :
    Indistinguishable (hU.continuousQuadraticVariation hF)
      (hX.continuousQuadraticVariation hF) P := by
  let U := fun (t : ℝ≥0) (ω : Ω) => x + X.X t ω - rightLimit D t ω
  let V := fun (t : ℝ≥0) (ω : Ω) => rightLimit D t ω - x
  have hvEq : X.X - U = V := by
    funext t ω
    change X.X t ω - (x + X.X t ω - rightLimit D t ω) = rightLimit D t ω - x
    ring
  have hV : IsSemimartingale V F.rightCont P := hvEq ▸ (Prove2MeSourceProof.h_63e1469ea21d6ee826860dba hX hU)
  have hv : HasFiniteVariationPaths V P := by
    apply Filter.Eventually.of_forall
    intro ω
    have hm : Monotone (fun t : ℝ≥0 => V t ω) := fun _ _ hh => sub_le_sub_right ((avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω) hh) x
    exact (hm.monotoneOn Set.univ).locallyBoundedVariationOn
  have hsum : U + V = X.X := by
    funext t ω
    change (x + X.X t ω - rightLimit D t ω) + (rightLimit D t ω - x) = X.X t ω
    ring
  have htransfer (Y : ℝ≥0 → Ω → ℝ) (hY : IsSemimartingale Y F.rightCont P) (he : U + V = Y) :
      Indistinguishable (hU.continuousQuadraticVariation hF) (hY.continuousQuadraticVariation hF) P := by
    subst Y
    have h := continuousQuadraticVariation_add_finiteVariation_stochlean hU hV hY hF hv
    filter_upwards [h] with ω hh t
    exact (hh t).symm
  exact htransfer X.X hX hsum
