-- Prove2me | solution 1 for Erdos910.Rudin.Plane.subset_of_isStrip
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:42:40.258637+00:00
-- url     : https://prove2.me/submissions/a07fca40-0550-4a10-a7d2-3798a750ab32

import Mathlib
import Definitions.hex_fa.hex_7d.Def_Rudin_Continuum_Strips
import Theorems.hex_98.hex_4c.Thm_Erdos910_Rudin_Plane_closure_diff_carrier

section
open Set Metric Topology

namespace Erdos910.Rudin

noncomputable section

namespace Plane

open Chains
open RudinSeq (Section)

theorem ends_subset (U : Section Q) : U.ends ⊆ closure U.carrier \ U.carrier :=
  union_subset inter_subset_left inter_subset_left

section piece

variable (U : Section Q) {d : ℕ} {pc : Piece}
  (h : IsPiece (base planeHomeomorph) (U.k + 1) d U.i (U.j + 1) pc)
include h

end piece

end Plane

end

end Erdos910.Rudin
end

open Set Metric Topology
open Erdos910
open Erdos910.Rudin
open Erdos910.Rudin.Plane
open Erdos910.Rudin.Chains
open Erdos910.Rudin.RudinSeq(Section)
theorem solution {X X' : Section Q} (h : X'.IsStrip X) {C : Set E} (hC : IsPreconnected C)
    (hCX : C ⊆ X.carrier) (hne : (C ∩ X'.carrier).Nonempty) : C ⊆ X'.carrier := by
  have hCI : C ⊆ Q.I := fun z hz => (hCX hz).1
  have key : C ⊆ interior X'.links ∪ (closure X'.carrier)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ closure X'.carrier
    · left
      by_contra hn
      have h1 : z ∈ X'.ends := by
        rw [← closure_diff_carrier]; exact ⟨hz', fun h => hn h.2⟩
      exact (ends_subset X (h.2 h1)).2 (hCX hz)
    · exact Or.inr hz'
  rcases isPreconnected_iff_subset_of_disjoint.1 hC _ _ isOpen_interior
      isClosed_closure.isOpen_compl key (by
        ext z
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and, not_not]
        intro hz hzi
        exact subset_closure ⟨hCI hz, hzi⟩) with h1 | h2
  · exact fun z hz => ⟨hCI hz, h1 hz⟩
  · obtain ⟨z, hzC, hzX⟩ := hne
    exact absurd (subset_closure hzX) (h2 hzC)
