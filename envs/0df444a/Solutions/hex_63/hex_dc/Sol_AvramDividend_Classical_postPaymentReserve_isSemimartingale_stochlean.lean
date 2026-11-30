-- Prove2me | solution 1 for AvramDividend.Classical.postPaymentReserve_isSemimartingale_stochlean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:53:11.207759+00:00
-- url     : https://prove2.me/submissions/cb11a0c6-3d58-4633-8a75-3742e3a0862a

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_5a.hex_37.Def_StochLean_Probability_Process_Semimartingale_Basic_F001
import Definitions.hex_73.hex_84.Def_StochLean_Probability_Process_Filtration_Usual_F001
import Definitions.hex_c7.hex_4a.Def_SourceProof_00a8a291a5ec377d57feab0f
import Definitions.hex_ab.hex_76.Def_SourceProof_6ed3c177b9234dc2ab8ed747
import Definitions.hex_8e.hex_cd.Def_SourceProof_63e1469ea21d6ee826860dba
import Definitions.hex_5c.hex_79.Def_SourceProof_0f1f1b63b3e52165c8596e25
import Definitions.hex_ff.hex_62.Def_SourceProof_31d0de13ef1656df97c05a7d
import Theorems.hex_11.hex_b4.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_has_leftLimits
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hF : 𝓕.rightCont.IsUsual P)
    (hX : IsSemimartingale X.X 𝓕.rightCont P) :
    IsSemimartingale (fun t ω => x + X.X t ω - rightLimit D t ω) 𝓕.rightCont P := by
  have hm : HasMonotonePaths (fun t ω => rightLimit D t ω) P :=
    ae_of_all P (fun ω => avram_wave3_03_dividendStrategy_rightLimit_monotone D hD ω)
  have hc : HasCadlagPaths (fun t ω => rightLimit D t ω) P := by
    apply ae_of_all P
    intro ω
    refine ⟨fun t => dividendStrategy_rightLimit_rightContinuous D hD ω t, ?_⟩
    intro t ht
    exact dividendStrategy_rightLimit_has_leftLimits D hD ω t
      (bot_lt_iff_ne_bot.mpr ht)
  have hd := Prove2MeSourceProof.h_00a8a291a5ec377d57feab0f
    (Prove2MeSourceProof.h_6ed3c177b9234dc2ab8ed747 hm)
    (dividendStrategy_rightLimit_adapted_rightCont D hD) hF hc
  have hx : IsSemimartingale (fun (_ : ℝ≥0) (_ : Ω) => x) 𝓕.rightCont P :=
    Prove2MeSourceProof.h_0f1f1b63b3e52165c8596e25 measurable_const
  exact Prove2MeSourceProof.h_63e1469ea21d6ee826860dba
    (Prove2MeSourceProof.h_31d0de13ef1656df97c05a7d hx hX) hd
