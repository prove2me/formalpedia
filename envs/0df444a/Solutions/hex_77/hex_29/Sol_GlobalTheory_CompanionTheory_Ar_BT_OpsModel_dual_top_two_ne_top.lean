-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_top_two_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:54:35.057789+00:00
-- url     : https://prove2.me/submissions/b55e4c35-8682-4271-be44-00015eec1cc2

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
import Theorems.hex_d1.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_dual_top_le_mu
import Theorems.hex_03.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_mu_int_ne_top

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
theorem _root_.solution : dualOrder (⊤ : Subalgebra ℤ (ℤˣ → ℤ)) ≠ ⊤ := by
  haveI : Nontrivial (ℤˣ →* ℤˣ) := ⟨1, MonoidHom.id _, fun h => by
    have := DFunLike.congr_fun h (-1); simp at this⟩
  intro h
  exact mu_int_ne_top (eq_top_iff.2 (h ▸ dual_top_le_mu))
end GlobalTheory.CompanionTheory.Ar.BT.OpsModel
