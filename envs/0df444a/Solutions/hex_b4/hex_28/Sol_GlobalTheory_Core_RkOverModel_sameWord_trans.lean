-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.sameWord_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:42:44.010935+00:00
-- url     : https://prove2.me/submissions/fd45e2c9-a161-40a2-8c84-3c8479111a22

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ec.hex_5c.Thm_GlobalTheory_Core_Rk_SameWord_exists_place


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
theorem _root_.solution {D D' D'' : D7} {u : D.what₂.Word} {u' : D'.what₂.Word} {u'' : D''.what₂.Word}
    (h : SameWord D u D' u') (h' : SameWord D' u' D'' u'') : SameWord D u D'' u'' := by
  refine ⟨h.host.trans h'.host, h.unitVector_val_eq.trans h'.unitVector_val_eq, fun τ τ'' e => ?_⟩
  obtain ⟨τ', e1, e2⟩ := h.exists_place τ
  exact e2.trans (h'.hc_eq τ' τ'' (e1.symm.trans e))
end GlobalTheory.Core.RkOverModel
