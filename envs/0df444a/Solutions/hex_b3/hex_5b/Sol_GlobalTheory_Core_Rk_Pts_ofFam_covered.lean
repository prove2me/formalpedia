-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Pts.ofFam_covered
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:50:42.036557+00:00
-- url     : https://prove2.me/submissions/c8731062-76ef-4bf2-a7ab-9fca4cf02fb4

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Theorems.hex_63.hex_06.Thm_P2M_GlobalTheory_Core_Rk_sameTops_iff__ac295372ca9b
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
namespace GlobalTheory.Core.Rk
namespace Pts
theorem _root_.solution {ε : ℝ} (F : FamCore ε) : (Pts.ofFam F).Covered := by
  refine ⟨F.x1 + 1, fun x hx i₀ u₀ hu => ?_⟩
  obtain ⟨i, h1, h2⟩ := F.coverS x (by linarith) i₀ u₀ hu
  exact ⟨i, h1, (sameTops_iff₂ (F.L x i) (F.L x i₀) (congrArg Ranks.k (F.R_eq x i i₀))).2 h2⟩
end Pts
end GlobalTheory.Core.Rk
