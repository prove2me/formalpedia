-- Prove2me | solution 1 for Formalism.L2.Th1.E.AnalyticTransW_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:56:31.889271+00:00
-- url     : https://prove2.me/submissions/5c435f20-8bcc-4266-95ac-ab0b863ff2ff

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_2d.hex_45.Thm_Formalism_L2_Th1_E_TransW_nsmul_ptW
import Theorems.hex_e7.hex_9e.Thm_Formalism_L2_Th1_E_TransW_restrict
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_01.hex_13.Thm_Formalism_L2_Th1_E_AnaSysW_cc_gW
import Theorems.hex_b1.hex_89.Thm_Formalism_L2_Th1_E_Tor_norm_natCast
import Theorems.hex_e5.hex_86.Thm_Formalism_L2_Th1_E_Tor_restrict
import Theorems.hex_ac.hex_d7.Thm_Formalism_L2_Th1_E_transUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open TransW
open Classical
namespace Formalism.L2.Th1.E
theorem _root_.solution (hS : AnalyticSysW) (hA : PtWAdd) (hZ : PtWZero) : AnalyticTransW := by
  intro l _ L ι W hU hW t N _ hlN hNt ht
  obtain ⟨hIP, hTS⟩ := restrict hS hA hZ hU hW t N hlN hNt
  have h := transUnit ℂ_[l] W hW (AddSubgroup.zmultiples t) _ _ hIP hTS
    ⟨t, AddSubgroup.mem_zmultiples t⟩ N (Tor.norm_natCast l hlN)
    (by
      change N • ptW l L ι W t = 0
      rw [nsmul_ptW hA hU]
      exact (hZ l L ι W hU _).2 hNt)
    (fun h0 => ht ((hZ l L ι W hU t).1 h0))
  simpa only [AnaSysW.cc_gW] using h
end Formalism.L2.Th1.E
