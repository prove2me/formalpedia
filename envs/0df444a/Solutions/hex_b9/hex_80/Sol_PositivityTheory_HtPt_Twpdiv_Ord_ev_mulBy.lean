-- Prove2me | solution 1 for PositivityTheory.HtPt.Twpdiv.Ord.ev_mulBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:57:29.353893+00:00
-- url     : https://prove2.me/submissions/f47400b0-21f8-4f89-8d77-2b46778d77b9

import Mathlib
import Definitions.hex_5e.hex_1f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PairingExtends
import Definitions.hex_0a.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpdivHopf
import Theorems.hex_c4.hex_14.Thm_PositivityTheory_HtPt_Twpdiv_Ord_evHom_apply
import Theorems.hex_04.hex_37.Thm_GlobalTheory_PDiv_comp_mulBy_pts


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
theorem _root_.solution (t : T) (k : ℕ) (f : Ord h) : ev h t (mulBy R (Ord h) k f) = ev h (t ^ k) f := by
  have h1 := comp_mulBy_pts (ev h t) k
  rw [← evHom_apply, ← map_pow] at h1
  exact DFunLike.congr_fun h1 f
end PositivityTheory.HtPt.Twpdiv.Ord
