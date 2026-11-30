-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.mu_two_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:57:24.949783+00:00
-- url     : https://prove2.me/submissions/735766e8-7762-4e43-bd50-ae62b8929e45

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Theorems.hex_b5.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_char_mem_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]
namespace GlobalTheory.CompanionTheory.Ar.BT.OpsModel
theorem _root_.solution : muOrder ℤ ℤˣ ≠ ⊥ := by
  intro h
  have h1 := char_mem_mu (R := ℤ) (MonoidHom.id ℤˣ)
  rw [h, Algebra.mem_bot] at h1
  obtain ⟨r, hr⟩ := h1
  have a := congrFun hr 1
  have b := congrFun hr (-1)
  simp at a b
  omega
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
