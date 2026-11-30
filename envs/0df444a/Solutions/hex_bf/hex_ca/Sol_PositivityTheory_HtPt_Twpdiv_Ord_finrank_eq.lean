-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpdiv.Ord.finrank_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:52.264893+00:00
-- url     : https://prove2.me/submissions/f584357b-75ba-419a-8833-47f4e6aac913

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpdiv
open TensorProduct GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.PDiv Coalgebra Bialgebra WithConv
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] {A : Subalgebra R (T → R)}
open PositivityTheory.HtPt.Twpdiv.Ord
variable (h : IsHopfOrder A)
variable [Finite T]
namespace PositivityTheory.HtPt.Twpdiv.Ord
theorem _root_.solution [IsDomain R] : Module.finrank R (Ord h) = Nat.card T := by
  have := Fintype.ofFinite T
  obtain ⟨d, hd, hA⟩ := h.full
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card R]
  apply le_antisymm
  · exact LinearMap.finrank_le_finrank_of_injective (f := A.val.toLinearMap ∘ₗ (equiv h).toLinearMap)
      (Subtype.val_injective.comp (equiv h).injective)
  · refine LinearMap.finrank_le_finrank_of_injective (f := (equiv h).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict A.toSubmodule (d • LinearMap.id) hA) ?_
    intro u v huv
    have h1 : d • u = d • v := congrArg Subtype.val ((equiv h).symm.injective huv)
    funext t
    exact mul_left_cancel₀ hd (congrFun h1 t)
end PositivityTheory.HtPt.Twpdiv.Ord
