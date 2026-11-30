-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_closed_of_max_46c6a8870bed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:46:08.174034+00:00
-- url     : https://prove2.me/submissions/1367014d-3dc0-4dcd-b6e3-fde10d6aac14

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
variable {M} {π : C} (hπ : π ∈ M) (h0 : π ≠ 0) (h1 : ‖π‖ < 1) (hD : Disc M π)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (hM : Maximal (fun M => Disc M π) M) : IsClosed (M : Set C) := by
  have : Disc M.topologicalClosure π := fun x hx hx0 => by
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (show x ∈ closure (M : Set C) from hx) ‖x‖
      (norm_pos_iff.mpr hx0)
    rw [dist_comm, dist_eq_norm] at hxy
    have e : ‖y‖ = ‖x‖ := by
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hxy.ne
      rwa [sub_add_cancel, max_eq_right hxy.le] at this
    obtain ⟨n, hn⟩ := hM.1 y hy (by rintro rfl; exact hx0 (by simpa using e.symm))
    exact ⟨n, e ▸ hn⟩
  exact isClosed_of_closure_subset (hM.2 this M.le_topologicalClosure)
end Formalism.BasicNotions.Examples₂.Ur
