-- Prove2me | solution 1 for N4Code.exists_ne_fin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:10.127913+00:00
-- url     : https://prove2.me/submissions/edc3a9a4-ecac-4593-837a-9760f0f6df48

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n) (t : Fin n) : ∃ u : Fin n, u ≠ t := by
  have h0n : 0 < n := by omega
  have h1n : 1 < n := by omega
  by_cases ht : t = ⟨0, h0n⟩
  · refine ⟨⟨1, h1n⟩, ?_⟩
    intro h
    have hv : (⟨1, h1n⟩ : Fin n) = ⟨0, h0n⟩ := by rw [h, ht]
    have hval := congrArg Fin.val hv
    norm_num at hval
  · exact ⟨⟨0, h0n⟩, fun h => ht h.symm⟩
end N4Code
