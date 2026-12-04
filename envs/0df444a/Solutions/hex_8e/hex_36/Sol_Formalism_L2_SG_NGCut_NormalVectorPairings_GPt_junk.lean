-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.GPt_junk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:57:27.745863+00:00
-- url     : https://prove2.me/submissions/b9f95462-bd13-48bd-a794-c7e61d3083c2

import Mathlib
import Definitions.hex_ee.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelCOfOcc
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_32.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepNormOneOfLeaves
import Definitions.hex_79.hex_73.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorEqPointMinor
import Theorems.hex_cf.hex_cf.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_leadingMinor_eq_pointMinor
import Theorems.hex_25.hex_80.Thm_P2M_Formalism_L2_SG_NGCut_NormalVectorPairings_conjF_star__44759e2b5638
import Theorems.hex_71.hex_6d.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dlast_eq
import Theorems.hex_d0.hex_24.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dr_eq
import Theorems.hex_98.hex_61.Thm_Formalism_MainNotions_S_Inh_zero_of_gram_point_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) :
    GPt ((Tu D u : ℕ) * (Tu D u' : ℕ)) (toPts (Formalism.L2.SG.PairVal.junkPoint D u u')) = 0 := by
  have h := (Formalism.MainNotions.S.Inh.zero_of_gram_point_exists D u u').choose_spec
  unfold Formalism.MainNotions.S.LocalSplitGroups.Gpt at h
  unfold Formalism.L2.SG.PairVal.junkPoint GPt
  rw [LeadingMinorIntegrality.dlast_eq, LeadingMinorIntegrality.dr_eq, leadingMinor_eq_pointMinor _ _ le_rfl, leadingMinor_eq_pointMinor _ _ (Nat.le_succ _),
    ← conjF_star', ← conjF_star']
  convert h using 3
  all_goals first
    | rfl
    | (push_cast; rfl)
    | norm_cast
end Formalism.L2.SG.NGCut.NormalVectorPairings
