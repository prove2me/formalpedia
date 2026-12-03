-- Prove2me | solution 1 for LateralTheory.E.FiltrationLevelBase.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:46:16.490613+00:00
-- url     : https://prove2.me/submissions/e3fb4d0f-5778-4c87-a2c9-03b84ae97fb2

import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
import Definitions.hex_a8.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanRelations
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
import Theorems.hex_64.hex_37.Thm_LateralTheory_E_FiltrationLevelBase_Filt_of
import Theorems.hex_e1.hex_cd.Thm_LateralTheory_E_CechFiltPf_Filt_of
import Theorems.hex_36.hex_84.Thm_LateralTheory_E_FiltrationLevelInjectivity_LevelInj_of
import Theorems.hex_42.hex_5b.Thm_LateralTheory_E_TruncationCokernelLevelRelations_LvlRel_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
  LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.FiltrationLevelBase
namespace LateralTheory.E.FiltrationLevelBase
theorem _root_.solution (h0 : Step0) : LateralTheory.E.RelDescPf.LevelInj :=
  LateralTheory.E.FiltrationLevelInjectivity.LevelInj_of (Filt_of h0) LateralTheory.E.TruncationCokernelLevelRelations.LvlRel_of
end LateralTheory.E.FiltrationLevelBase
