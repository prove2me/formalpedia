-- Prove2me | solution 1 for Gabric2026.coprime_tree_unique
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:05:27.202166+00:00
-- url     : https://prove2.me/submissions/4ba0d897-41c7-4a71-b53e-07d04c71d6c8

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem nodeOf_concat (p : List Bool) (c : Bool) : nodeOf (p ++ [c]) = child c (nodeOf p) := by
  simp [nodeOf, List.foldl_append]

theorem node_pos (p : List Bool) : 0 < (nodeOf p).1 ∧ 0 < (nodeOf p).2 := by
  induction p using List.reverseRecOn with
  | nil => simp [nodeOf]
  | append_singleton p c ih =>
    rw [nodeOf_concat]
    generalize nodeOf p = v at ih ⊢
    obtain ⟨a, b⟩ := v
    cases c <;> simp only [child] at ih ⊢ <;> omega

theorem coprime_tree_unique_arch (p q : List Bool) (h : nodeOf p = nodeOf q) : p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil =>
    rcases List.eq_nil_or_concat q with rfl | ⟨q', d, rfl⟩
    · rfl
    · exfalso
      rw [List.concat_eq_append, nodeOf_concat] at h
      have hq := node_pos q'
      generalize nodeOf q' = v at h hq
      obtain ⟨a, b⟩ := v
      cases d <;> simp only [nodeOf, child, List.foldl_nil, Prod.mk.injEq] at h hq <;> omega
  | append_singleton p c ih =>
    rcases List.eq_nil_or_concat q with rfl | ⟨q', d, rfl⟩
    · exfalso
      rw [nodeOf_concat] at h
      have hp := node_pos p
      generalize nodeOf p = v at h hp
      obtain ⟨a, b⟩ := v
      cases c <;> simp only [nodeOf, child, List.foldl_nil, Prod.mk.injEq] at h hp <;> omega
    · rw [List.concat_eq_append, nodeOf_concat, nodeOf_concat] at h
      have hp := node_pos p
      have hq := node_pos q'
      have key : c = d ∧ nodeOf p = nodeOf q' := by
        generalize nodeOf p = v at h hp
        generalize nodeOf q' = w at h hq
        obtain ⟨a, b⟩ := v
        obtain ⟨a', b'⟩ := w
        cases c <;> cases d <;> simp only [child, Prod.mk.injEq] at h hp hq <;>
          first
          | exact ⟨rfl, Prod.ext (by omega) (by omega)⟩
          | (exfalso; omega)
      obtain ⟨rfl, hv⟩ := key
      rw [ih q' hv, List.concat_eq_append]

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution (p q : List Bool) (h : nodeOf p = nodeOf q) : p = q := by
  apply Gabric2026.coprime_tree_unique_arch <;> assumption
