-- Prove2me | solution 1 for PositivityTheory.DualRT.duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:34:25.00321+00:00
-- url     : https://prove2.me/submissions/908f76f4-652b-4af9-a053-58b71cb13a12

import Mathlib
import Definitions.hex_6f.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_SurjAllOfHodge
import Definitions.hex_67.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_88.hex_5e.Def_Development_WeilBound_CoreStatements_AbelianDeRhamStructure_AbelianDeRhamPages_AbelianDeRhamStructureOfPage
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Definitions.hex_12.hex_e5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_AbelianDeRhamDuality
import Theorems.hex_90.hex_6f.Thm_PositivityTheory_DualRT_surjAll
import Theorems.hex_bc.hex_dd.Thm_AbelianDeRhamStructureFromPages_Adrs_abelianDeRhamStructure_of_page
import Theorems.hex_a3.hex_4f.Thm_CrystallinePoints_Pd_duality_of_surjAll
import Theorems.hex_cb.hex_95.Thm_GlobalTheory_abelianDeRhamStructure_toFree
import Theorems.hex_61.hex_bf.Thm_MainStatements_Hodge_Free_abelianDeRhamPage


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open PositivityTheory PositivityTheory.DualRT
open GlobalTheory.Published
namespace PositivityTheory.DualRT
theorem _root_.solution : AbelianDeRham.Duality :=
  have hS := AbelianDeRhamStructureFromPages.Adrs.abelianDeRhamStructure_of_page MainStatements.Hodge.Free.abelianDeRhamPage
  CrystallinePoints.Pd.duality_of_surjAll (GlobalTheory.abelianDeRhamStructure_toFree hS) hS.2.1 hS.2.2 surjAll
end PositivityTheory.DualRT
