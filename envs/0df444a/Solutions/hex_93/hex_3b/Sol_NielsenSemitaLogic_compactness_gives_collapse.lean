-- Prove2me | solution 1 for NielsenSemitaLogic.compactness_gives_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:17:46.494582+00:00
-- url     : https://prove2.me/submissions/47e35d3f-c22a-4459-9ee6-6406ece69318

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
open NielsenSemitaLogic

theorem solution {X : Type} {L : LevinCover X}
    (E : SATEncoding L) (C : CompactClosure E)
    (hcov : CoversClosure E C) : UniformCollapse L := by
  let _ := E.top
  have hmono : Monotone E.openStage := monotone_nat_of_le_succ E.openStage_nested
  have key : ∀ (hcov : CoversClosure E C), UniformCollapse L := by
    intro hcov
    obtain ⟨K, hK⟩ := C.isCompact.elim_directed_cover E.openStage
      (fun k => E.openStage_isOpen k) hcov hmono.directed_le
    exact ⟨K, fun φ => (E.encode_respects K φ).2 (hK (C.contains_image φ))⟩
  have key2 : NoBoundaryEscape E C → UniformCollapse L := by
    intro h
    apply key
    intro x hx
    by_cases hx2 : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := hx2
      obtain ⟨k, hk⟩ := L.exhaustive φ
      exact Set.mem_iUnion.2 ⟨k, (E.encode_respects k φ).1 hk⟩
    · push_neg at hx2
      exact Set.mem_iUnion.2 (h x hx hx2)
  exact key hcov
