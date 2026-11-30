-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.phiIt_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:06:39.889892+00:00
-- url     : https://prove2.me/submissions/9bd52ea4-f434-473d-9157-726ec3b18421

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_0e.hex_72.Thm_Formalism_ExponentWindows_E_S1_phiIt_smul
import Theorems.hex_f1.hex_51.Thm_Formalism_ExponentWindows_E_S1_phiIt_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (c i' : ZMod n) (a b : ℕ) (h : i' = c + (a : ZMod n)) {v : V}
    (hv : v ∈ L.pull c a) : L.phiIt i' b v ∈ L.pull c (a + b) := by
  unfold Lat.pull at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [phiIt_comp L c i' a b h]
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  | zero => rw [phiIt_map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [phiIt_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [phiIt_smul]; exact Submodule.smul_mem _ _ hx
end Formalism.ExponentWindows.E.S1
