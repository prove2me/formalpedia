-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.sameWord_self_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:42:40.760971+00:00
-- url     : https://prove2.me/submissions/078f68c1-aca8-4d70-9a83-d1fc13e668bb

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh
namespace GlobalTheory.Core.RkOverModel
theorem _root_.solution (D : D7) (u u' : D.what₂.Word) : SameWord D u D u' ↔ D.hcW u = D.hcW u' := by
  constructor
  · intro h
    funext τ
    exact eq_of_heq (h.hc_eq τ τ HEq.rfl)
  · intro h
    exact ⟨SameHost.refl D, rfl, fun τ τ' e => by rw [D.eTau.injective (eq_of_heq e), h]⟩
end GlobalTheory.Core.RkOverModel
