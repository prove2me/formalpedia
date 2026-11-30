-- Prove2me | solution 1 for SensitivityUnaryOrdinaryGlobalNumeric.mem_states
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:57:48.45068+00:00
-- url     : https://prove2.me/submissions/774dbc55-f5da-472e-b0bb-b445ddce00cb

import Definitions.hex_48.hex_28.Def_Sensitivity214439_Phase0_Solutions_UnaryOrdinaryGlobalNumeric
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace SensitivityLocalNumeric
end SensitivityLocalNumeric
namespace SensitivityUnaryOrdinaryGlobalNumeric
end SensitivityUnaryOrdinaryGlobalNumeric


/-! A direct finite certificate for ordinary unary global gains.  The states
record target heads, guard heads, and distinct donors outside those heads. -/
open SensitivityUnaryOrdinaryGlobalNumeric
open SensitivityLocalNumeric


theorem _root_.solution (q : ℕ) (enabled : Bool) (s : SensitivityUnaryOrdinaryGlobalNumeric.State)
    (ht : s.targets ≤ 2*q+1) (hg : s.guards ≤ 2*q+3)
    (hdisabled : enabled = false → s.guards = 0)
    (he : s.external ≤ outside q s) : s ∈ states q enabled  := by
  obtain ⟨t, g, e⟩ := s
  unfold states
  simp only [List.mem_flatMap, List.mem_map, SensitivityUnaryOrdinaryGlobalNumeric.State.mk.injEq, List.mem_range]
  refine ⟨t, by simp at ht; omega, g, ?_, e, ?_, rfl, rfl, rfl⟩
  · cases enabled
    · have := hdisabled rfl; simp at this ⊢; omega
    · simp at hg ⊢; omega
  · unfold outside inside at he; simp at he; omega


