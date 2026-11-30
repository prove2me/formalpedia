-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.hom_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:45.911485+00:00
-- url     : https://prove2.me/submissions/996ea834-6326-4e39-95f8-070a1623c2be

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_04.hex_31.Thm_Formalism_ExponentWindows_E_S1_mem_pull
import Theorems.hex_a4.hex_bd.Thm_Formalism_ExponentWindows_E_S1_hom_phiIt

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
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
  {L : Lat B n V} {L' : Lat B n V'} (h : LatHom L L')
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution (c : ZMod n) (k : ℕ) {v : V} (hv : v ∈ L.pull c k) : h.f v ∈ L'.pull c k := by
  have : L.pull c k ≤ (L'.pull c k).comap h.f := by
    apply Submodule.span_le.2
    rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hom_phiIt]
    exact mem_pull L' c k (h.map_N _ _ hu)
  exact this hv
end Formalism.ExponentWindows.E.S1
