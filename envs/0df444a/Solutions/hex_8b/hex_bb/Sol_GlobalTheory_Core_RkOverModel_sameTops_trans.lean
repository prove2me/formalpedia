-- Prove2me | solution 1 for GlobalTheory.Core.RkOverModel.sameTops_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:42:59.640465+00:00
-- url     : https://prove2.me/submissions/19a0e1d4-ec2e-4309-b19d-0b7b083fd582

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
import Theorems.hex_39.hex_42.Thm_Formalism_FrobeniusOrbits_mem_Psi_iff
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff
import Theorems.hex_f6.hex_fa.Thm_GlobalTheory_Core_Rk_SameHost_exists_top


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
theorem _root_.solution {D D' D'' : D7} (hh : SameHost D D') (h : SameTops D D') (h' : SameTops D' D'') : SameTops D D'' := by
  intro τ τ'' t t'' k k'' e e'' ht
  obtain ⟨t', ht'⟩ := hh.exists_top t
  have k' : 0 < D'.R.k := by have := D'.R.m_add_three_le_k; omega
  have e' : (D'.eTau (D'.eTau.symm ⟨D'.R.tau1 t', (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩) : D'.R.GG) =
      D'.R.tau1 t' := by rw [Equiv.apply_symm_apply]
  obtain ⟨a, b⟩ := h _ _ t t' k k' e e' ht'
  obtain ⟨c, d⟩ := h' _ _ t' t'' k' k'' e' e'' (ht'.symm.trans ht)
  exact ⟨a.trans c, b.trans d⟩
end GlobalTheory.Core.RkOverModel
