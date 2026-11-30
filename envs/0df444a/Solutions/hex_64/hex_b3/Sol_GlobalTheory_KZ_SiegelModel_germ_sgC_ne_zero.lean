-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.germ_sgC_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:38.931666+00:00
-- url     : https://prove2.me/submissions/1a872169-0a07-4f01-98c5-331b4dc37c30

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_5a.hex_e4.Thm_GlobalTheory_KZ_SiegelModel_neBot_Hs
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_KZ_SiegelModel_sgC_coe
import Theorems.hex_df.hex_5c.Thm_GlobalTheory_Sieg_Model_multipliable_and_sg_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
namespace GlobalTheory.KZ.SiegelModel
theorem _root_.solution {c : ℕ} {x : Fin 2 → ℚ} (h : admitted c x) : ((sgC c x : ℂ → ℂ) : Mero) ≠ 0 := by
  intro h0
  rw [← Filter.Germ.coe_zero] at h0
  have hev := Filter.Germ.coe_eq.1 h0
  have := neBot_Hs
  obtain ⟨z, hz0, hzH⟩ := (hev.and (Filter.self_mem_codiscreteWithin Hs)).exists
  have hsg := (multipliable_and_sg_ne_zero h ⟨z, hzH⟩).2.2
  apply hsg
  have e : sgC c x z = sg c x ⟨z, hzH⟩ := sgC_coe c x ⟨z, hzH⟩
  rw [← e]
  exact hz0
end GlobalTheory.KZ.SiegelModel
