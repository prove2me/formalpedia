-- Prove2me | solution 1 for PositivityTheory.DualRT.surjAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:48:32.333601+00:00
-- url     : https://prove2.me/submissions/2fb79f59-c971-44c0-89f5-7e08220d4d95

import Mathlib
import Definitions.hex_6f.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_SurjAllOfHodge
import Definitions.hex_67.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_88.hex_5e.Def_Development_WeilBound_CoreStatements_AbelianDeRhamStructure_AbelianDeRhamPages_AbelianDeRhamStructureOfPage
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Definitions.hex_12.hex_e5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_AbelianDeRhamDuality
import Theorems.hex_aa.hex_5f.Thm_GlobalTheory_SmoothLift_crystallineSmoothLift_of_relations
import Theorems.hex_20.hex_25.Thm_MainStatements_Hodge_Free_abelianHodgeDeRham
import Theorems.hex_31.hex_d1.Thm_PositivityTheory_DualRT_surjAll_of_hodge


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
theorem _root_.solution : CrystallinePoints.Pd.SurjAll :=
  surjAll_of_hodge GlobalTheory.SmoothLift.crystallineSmoothLift_of_relations MainStatements.Hodge.Free.abelianHodgeDeRham
end PositivityTheory.DualRT
