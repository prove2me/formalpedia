-- Prove2me | solution 1 for PositivityTheory.BernsteinRamification.soCoinv_of_geo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:53:42.035998+00:00
-- url     : https://prove2.me/submissions/c6922420-6813-4f4b-830e-79907d690a02

import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_39.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Imports
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KCoinvOfNarrow
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SoCoinvOfNarrow
import Definitions.hex_cb.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMultiplicityOneIrreducibleGL
import Definitions.hex_7a.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCharOfCondLE
import Definitions.hex_bd.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinSplitOfNarrow
import Definitions.hex_e9.hex_d5.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_RamifiedMultiplicityOneOfGeometricFiltration
import Theorems.hex_3f.hex_cb.Thm_PositivityTheory_BernsteinRamification_narrowBern
import Theorems.hex_c3.hex_5f.Thm_GlobalTheory_CompanionTheory_SoCoinvNarrow_soCoinv_of_narrow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open PositivityTheory PositivityTheory.BernsteinRamification
namespace PositivityTheory.BernsteinRamification
theorem _root_.solution (hG : GlobalTheory.Published.GeometricLemmaFiltration) (hK : GlobalTheory.ThK.KFin) : PositivityTheory.ThKF.SoCoinv :=
  GlobalTheory.CompanionTheory.SoCoinvNarrow.soCoinv_of_narrow (narrowBern hG) hK
end PositivityTheory.BernsteinRamification
