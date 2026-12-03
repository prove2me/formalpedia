-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.lineUnif_vol_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:34:14.725264+00:00
-- url     : https://prove2.me/submissions/cf4bba8b-fb9c-426d-b3d8-25feb2c0230c

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Theorems.hex_36.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_lineUnif_vol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
theorem _root_.solution : 0 < lineUnif.vol 0 := by
  rw [lineUnif_vol, lintegral_pos_iff_support (by fun_prop)]
  have : Function.support (fun z : Fin 1 → ℂ => ENNReal.ofReal (((1 + ‖z 0‖ ^ 2) ^ 2)⁻¹)) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [this]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty
end GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
