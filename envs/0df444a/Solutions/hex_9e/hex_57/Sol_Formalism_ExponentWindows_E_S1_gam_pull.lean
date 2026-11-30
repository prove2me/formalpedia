-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gam_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:24:25.191762+00:00
-- url     : https://prove2.me/submissions/856f0c9e-b40a-49a8-8425-d5ca76d1c6e0

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_89.hex_da.Thm_Formalism_ExponentWindows_E_S1_gam_phiIt
import Theorems.hex_04.hex_31.Thm_Formalism_ExponentWindows_E_S1_mem_pull
import Theorems.hex_3d.hex_b2.Thm_Formalism_ExponentWindows_E_S1_gam_N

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
theorem _root_.solution (h1 : ∀ i, ∀ v ∈ L.N i, L.γ i v - v ∈ sm X (L.N i)) (c : ZMod n) (k : ℕ) {v : V}
    (hv : v ∈ L.pull c k) : L.γ (c + (k : ZMod n)) v ∈ L.pull c k := by
  unfold Lat.pull at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    rw [gam_phiIt L c _ k rfl]
    exact mem_pull L c k (gam_N L h1 c hu)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [L.γ_semi]; exact Submodule.smul_mem _ _ hx
end Formalism.ExponentWindows.E.S1
