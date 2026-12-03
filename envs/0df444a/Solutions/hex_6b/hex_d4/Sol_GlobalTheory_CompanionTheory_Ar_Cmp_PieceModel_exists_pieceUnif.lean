-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.exists_pieceUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:35:36.411429+00:00
-- url     : https://prove2.me/submissions/30f20a62-68f9-4d8e-bbe3-3f0753785728

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Theorems.hex_a3.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_lineUnif_vol_pos
import Theorems.hex_96.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_lineUnif_vol_lt_top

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
theorem _root_.solution :
    ∃ (S : AnSys 1 (Unit × Fin 2)) (U : PieceUnif S 2 1), 0 < U.vol 0 ∧ U.vol 0 < ⊤ :=
  ⟨sysFlag, lineUnif, lineUnif_vol_pos, lineUnif_vol_lt_top⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
