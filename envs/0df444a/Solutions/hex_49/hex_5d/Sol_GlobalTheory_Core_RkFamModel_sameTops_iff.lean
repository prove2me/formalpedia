-- Prove2me | solution 1 for GlobalTheory.Core.RkFamModel.sameTops_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:43:06.234933+00:00
-- url     : https://prove2.me/submissions/2caa0f9b-04d1-4b23-b548-018d75462afd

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
import Theorems.hex_c0.hex_ae.Thm_Formalism_HC_Frame_mem_Psi_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module
namespace GlobalTheory.Core.RkFamModel
theorem _root_.solution {D D' : D7} (L : SizeData₂ D) (L' : SizeData₂ D') (hk : D.R.k = D'.R.k) :
    SameTops D D' ↔ ∀ (t : D.host.TT) (t' : D'.host.TT),
      (t : D.R.A).val = (t' : D'.R.A).val → L.aT t = L'.aT t' ∧ L.bT t = L'.bT t' := by
  have h : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
  have h' : 0 < D'.R.k := by omega
  have hkr : (D.R.k : ℝ) = D'.R.k := by exact_mod_cast hk
  constructor
  · intro H t t' ht
    have e1 : (D.eTau (D.eTau.symm ⟨D.R.tau1 t, (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩) : D.R.GG) = D.R.tau1 t := by
      rw [Equiv.apply_symm_apply]
    have e2 : (D'.eTau (D'.eTau.symm ⟨D'.R.tau1 t', (Formalism.HC.Frame.mem_Psi_iff _).2 rfl⟩) : D'.R.GG) =
        D'.R.tau1 t' := by rw [Equiv.apply_symm_apply]
    obtain ⟨a, b⟩ := H _ _ t t' h h' e1 e2 ht
    obtain ⟨c1, c2⟩ := L.top_u _ t h e1
    obtain ⟨d1, d2⟩ := L'.top_u _ t' h' e2
    rw [a, d1] at c1
    rw [b, d2] at c2
    constructor
    · exact_mod_cast (by linarith : (L.aT t : ℝ) = L'.aT t')
    · exact_mod_cast (by linarith : (L.bT t : ℝ) = L'.bT t')
  · intro H τ τ' t t' h h' e1 e2 ht
    obtain ⟨a, b⟩ := H t t' ht
    obtain ⟨c1, c2⟩ := L.top_u _ t h e1
    obtain ⟨d1, d2⟩ := L'.top_u _ t' h' e2
    rw [a, hkr, ← d1] at c1
    rw [b, hkr, ← d2] at c2
    exact ⟨by exact_mod_cast c1, by exact_mod_cast c2⟩
end GlobalTheory.Core.RkFamModel
